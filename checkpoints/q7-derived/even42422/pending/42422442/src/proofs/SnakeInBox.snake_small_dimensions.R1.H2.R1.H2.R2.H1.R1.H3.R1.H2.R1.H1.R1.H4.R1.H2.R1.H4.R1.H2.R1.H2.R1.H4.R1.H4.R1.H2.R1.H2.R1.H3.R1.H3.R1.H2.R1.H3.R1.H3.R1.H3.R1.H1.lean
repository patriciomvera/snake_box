import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s24527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150539922645040398388) (lf 57349) (lf 57349)) (node (lf 61026184060967) (lf 1108015258960576620) (lf 61026184060967) (lf 61026184060967)) (lf 12544200348022960848916) (lf 66528306077753)) (node (node (lf 11476787339) (lf 85221278810120) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 9076861008551869251592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16980353237) (lf 3195173)) (node (node (lf 100615985488019) (lf 1130500273425743892) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548349) (lf 7305793436785970806798) (lf 1548349) (lf 1548349)) (lf 13282196226605860028488) (lf 3309941)) (node (node (lf 1368103) (lf 1130504673351368752) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9076861023945032040484) (lf 1646665) (lf 1646665)) (lf 132507124990128) (lf 1671244))) (node (node (node (lf 4630618117) (lf 138550679928886) (lf 4630618117) (lf 4630618117)) (node (lf 8781442908838841073806) (lf 8707493781512778776584) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12618104422856248672278) (lf 1139548161054703836)) (node (node (lf 918828891447050372) (lf 747682759690207244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617327796375) (lf 6051207673089068548108) (lf 100617327796375) (lf 100617327796375)) (lf 876647) (lf 3211569)) (node (node (lf 153935386165256) (lf 738675561106538518) (lf 153935386165256) (lf 153935386165256)) (node (lf 16980091053) (lf 828743702276407316) (lf 16980091053) (lf 16980091053)) (lf 132507057873069) (lf 116558702215196)) (node (node (lf 12416508069) (lf 1130511270958104632) (lf 12416508069) (lf 12416508069)) (node (lf 630859) (lf 1062950674377801784) (lf 630859) (lf 630859)) (lf 68727597867061) (lf 7379508363183486566428))) (node (node (node (lf 1006706695) (lf 9298276022413756923988) (lf 1006706695) (lf 1006706695)) (node (lf 12953460909) (lf 6789077433839769534472) (lf 12953460909) (lf 12953460909)) (lf 16711950549) (lf 3162371)) (node (node (lf 1543675923) (lf 1107970729880502284) (lf 1543675923) (lf 1543675923)) (node (lf 11511308769138242404404) (lf 7305793435686459179020) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 7852630117) (lf 3293509)) (node (node (lf 12684861589) (lf 1130537656955863062) (lf 12684861589) (lf 12684861589)) (node (lf 4362592313) (lf 738672809240461334) (lf 4362592313) (lf 4362592313)) (lf 8855504637150434525356) (lf 105564793733166)) (node (node (lf 11611234443) (lf 1062957274601717828) (lf 11611234443) (lf 11611234443)) (node (lf 990904631520952460) (lf 9076870070726705397868) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104664461493) (lf 9150395795362336374814))) (node (node (node (lf 13355835527) (lf 1130481580922486792) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 9076626821371245559816) (lf 64324987297813) (lf 64324987297813)) (lf 2056403) (lf 3522835)) (node (node (lf 99516339626117) (lf 891797947900542990) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564861) (lf 675618016410648590) (lf 1564861) (lf 1564861)) (lf 7047274535) (lf 3195235)) (node (node (lf 15101075613) (lf 1130504672680280102) (lf 15101075613) (lf 15101075613)) (node (lf 112713432342661) (lf 1107967979624923158) (lf 112713432342661) (lf 112713432342661)) (lf 62129856946281) (lf 117659958689846)) (node (node (lf 130303739125901) (lf 1107994370387132486) (lf 130303739125901) (lf 130303739125901)) (lf 925769) (lf 136905775308983) (lf 6715425586424339398702)))) (node (node (node (node (lf 1138821) (lf 131953475846196) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 1108016360619688046) (lf 61026049777679) (lf 61026049777679)) (lf 16443416787) (lf 16712130745)) (node (node (lf 1155085) (lf 1071941932593037320) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 7231763265011608305676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16980353181) (lf 3326245)) (node (node (lf 819742003734659206) (lf 891797948303196180) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 6124994653782087483412) (lf 4094074925) (lf 4094074925)) (lf 15906726059) (lf 3342711)) (node (node (lf 1324114368627269638) (lf 1130512369932877872) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7047028807) (lf 1107976775717945382) (lf 7047028807) (lf 7047028807)) (lf 7986913395) (lf 1753174))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 7305550239107557474312) (lf 1450033) (lf 1450033)) (lf 14967038151) (lf 9335178535360133824700)) (node (node (lf 1171471) (lf 1130504670935449612) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 7305586270103599759372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892581) (lf 3277113)) (node (node (lf 253979) (lf 1130500273559961622) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 882786897804951572) (lf 4362592287) (lf 4362592287)) (lf 139104396091621) (lf 95668115193886)) (node (node (lf 12416508041) (lf 138001058168888) (lf 12416508041) (lf 12416508041)) (node (lf 1679437) (lf 9002902928456405270596) (lf 1679437) (lf 1679437)) (lf 112434676557187077582389300) (lf 7896026204447548293148))) (node (node (node (lf 1543626759) (lf 138552827412566) (lf 1543626759) (lf 1543626759)) (node (lf 3691421747) (lf 8707538817509052563464) (lf 3691421747) (lf 3691421747)) (lf 136354475983060) (lf 3318163)) (node (node (lf 14161191059) (lf 698140415144149006) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 891789699013197836) (lf 12953526455) (lf 12953526455)) (lf 7852564517) (lf 3342663)) (node (node (lf 10551960965571011592206) (lf 792723704772952100) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575609) (lf 7231952421693516349462) (lf 12953575609) (lf 12953575609)) (lf 1957999) (lf 136351119769646)) (node (node (lf 1053937981860438154) (lf 1098986071620747332) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1062970472097415308) (lf 9298276040563618382004) (lf 117658348077086))) (node (node (node (lf 7305658333200028598407) (lf 1130485978969063432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025331) (lf 9002893888271801679880) (lf 134702591025331) (lf 134702591025331)) (lf 9224371956932425629850) (lf 3490073)) (node (node (lf 954848892909928580) (lf 1062934733740933134) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056381) (lf 6789140487533087719438) (lf 2056381) (lf 2056381)) (lf 6912794663) (lf 3228009)) (node (node (lf 15033958556) (lf 1130512369261789222) (lf 15033958556) (lf 15033958556)) (node (lf 1026937276696404100) (lf 7305703376888051138596) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 62129856913457) (lf 109964048269376)) (node (node (lf 130304007577741) (lf 130852286480488) (lf 130304007577741) (lf 130304007577741)) (lf 1728595) (lf 9150697582724241866934) (lf 100067235512366)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (node (lf 131403519221903) (lf 5239505895649074839560) (lf 131403519221903) (lf 131403519221903)) (lf 16443416773) (lf 1024123)) (node (node (lf 9887797121270128132100) (lf 1107970729612066824) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424767508519) (lf 6051198665889813790732) (lf 65424767508519) (lf 65424767508519)) (lf 6376054815) (lf 3260711)) (node (node (lf 963870386419851398) (lf 1062934734143586324) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559221) (lf 7305586274501646270484) (lf 12953559221) (lf 12953559221)) (lf 1941613) (lf 3416479)) (node (node (lf 15503581351) (lf 1130533260654116912) (lf 15503581351) (lf 15503581351)) (node (lf 4899512329) (lf 8707755012281399296048) (lf 4899512329) (lf 4899512329)) (lf 16443662515) (lf 138555109113976))) (node (node (node (lf 10000375941) (lf 136352327729216) (lf 10000375941) (lf 10000375941)) (node (lf 1369155862660497452) (lf 6124985639985762959368) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 135804116164759) (lf 8389533793)) (node (node (lf 96217938911367) (lf 1130512367516958732) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 7305649320498383061004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990887) (lf 3375425)) (node (node (lf 1269907) (lf 891797948437413910) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 1098959680724336660) (lf 12953575607) (lf 12953575607)) (lf 139104396091565) (lf 1294366)) (node (node (lf 12416589961) (lf 1130534360702631992) (lf 12416589961) (lf 12416589961)) (node (lf 59928551661581) (lf 1107993268392362052) (lf 59928551661581) (lf 59928551661581)) (lf 136905641320629) (lf 7527172387765978988572))) (node (node (node (lf 4764917767) (lf 137997836312584) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 7305649318299359805448) (lf 12282388627) (lf 12282388627)) (lf 778323) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 738668412469018638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 9076861010750892507148) (lf 136902151184565) (lf 136902151184565)) (lf 15906676901) (lf 3539285)) (node (node (lf 12819095703) (lf 1130512369127571492) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305118384) (lf 7305793441184017317910) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507192058031) (lf 109963242962996)) (node (node (lf 59926672416805) (lf 108862053875782) (lf 59926672416805) (lf 59926672416805)) (lf 581647) (lf 2023543) (lf 6715425585324827770924))) (node (node (node (lf 13490004101) (lf 792718755695558664) (lf 13490004101) (lf 13490004101)) (node (lf 103916265447573) (lf 9002902895471056437256) (lf 103916265447573) (lf 103916265447573)) (lf 8389369941) (lf 3440925)) (node (node (lf 954862087519248516) (lf 1107970730014720014) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056383) (lf 8707601871202370748430) (lf 2056383) (lf 2056383)) (lf 16577781959) (lf 3195245)) (node (node (lf 10773348927599370608644) (lf 1130533259983028262) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12027736550504451858438) (lf 7305793448880598712356) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 62129722695729) (lf 112163608428616)) (node (node (lf 6936768500368374268044) (lf 135250333057128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16309215443) (lf 8121147509) (lf 7896026217641687826484)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 6124949611188743929864) (lf 131403384938639) (lf 131403384938639)) (lf 9003002017000365523092) (lf 2056427)) (node (node (lf 112710479093893) (lf 698139315498287116) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505339063) (lf 7305577262904345001996) (lf 135802505339063) (lf 135802505339063)) (lf 1843297) (lf 3457325)) (node (node (lf 3825393673) (lf 1098963531162615828) (lf 3825393673) (lf 3825393673)) (node (lf 12685058221) (lf 7305658332095684329492) (lf 12685058221) (lf 12685058221)) (lf 110016824881924623630630988) (lf 98966515908636)) (node (node (lf 100617059360903) (lf 1130537658700693552) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 9076680890955053170744) (lf 110514274869385) (lf 110514274869385)) (lf 9224480056519836713138) (lf 94568469331996))) (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (node (lf 106114751783085) (lf 666607518621007880) (lf 106114751783085) (lf 106114751783085)) (lf 15101255881) (lf 8121098305)) (node (node (lf 95668115988618) (lf 1071941932861472780) (lf 95668115988618) (lf 95668115988618)) (node (lf 8120639543) (lf 7305739392490930634764) (lf 8120639543) (lf 8120639543)) (lf 7315726437) (lf 3178821)) (node (node (lf 10478164980977407000588) (lf 1062934734277804054) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 6125057705276382412822) (lf 12819292319) (lf 12819292319)) (lf 130307497500845) (lf 136350985551916)) (node (node (lf 101166882275464) (lf 891820488761327684) (lf 101166882275464) (lf 101166882275464)) (node (lf 130306960629957) (lf 1107994367903989830) (lf 130306960629957) (lf 130306960629957)) (lf 139104933028053) (lf 116558702215196))) (node (node (node (lf 11208302727) (lf 138005084799003) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 8707610875103090622472) (lf 1482805) (lf 1482805)) (lf 1810587) (lf 3457291)) (node (node (lf 5704491029) (lf 1130500273023090702) (lf 5704491029) (lf 5704491029)) (node (lf 516157) (lf 9002677718788222386190) (lf 516157) (lf 516157)) (lf 1892455) (lf 3473755)) (node (node (lf 8191210140077751713934) (lf 1098968479434702884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953868503918762827780) (lf 9002902903167637831702) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 131957436268718) (lf 138550545711156)) (node (node (lf 90673421238059478307651596) (lf 1071965573368102982) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 630857) (lf 136905775538391) (lf 8855337969871575646252))) (node (node (node (lf 80396297311661228071944203) (lf 882790748243132424) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915996881045) (lf 1098953083654569992) (lf 103915996881045) (lf 103915996881045)) (lf 15101305045) (lf 3408159)) (node (node (lf 5838921751) (lf 738675560972320788) (lf 5838921751) (lf 5838921751)) (node (lf 1400987) (lf 9076590795872761413646) (lf 1400987) (lf 1400987)) (lf 13282196226605860044900) (lf 3482023)) (node (node (lf 12148056197) (lf 1130537658029604902) (lf 12148056197) (lf 12148056197)) (node (lf 117661167575174) (lf 8781541981979301953572) (lf 117661167575174) (lf 117661167575174)) (lf 7584161841) (lf 131954818023496)) (node (node (lf 8707709976289488437388) (lf 1099008061853302892) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1744981) (lf 8121147449) (lf 7527172400960118521908))))) (node (node (node (node (node (lf 90119) (lf 9298113875234985246772) (lf 90119) (lf 90119)) (node (lf 61026184060943) (lf 1130538762238869612) (lf 61026184060943) (lf 61026184060943)) (lf 12544308438262509879316) (lf 8121032761)) (node (node (lf 13624270987) (lf 137997836943368) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 5460875833932270125068) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832803997) (lf 3227941)) (node (node (lf 118209782145171) (lf 1130504671472320532) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 9076680867865308987406) (lf 4362575917) (lf 4362575917)) (lf 7449976939) (lf 3342709)) (node (node (lf 30239724199943) (lf 882802294390292528) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899528773) (lf 7305793449980110340134) (lf 4899528773) (lf 4899528773)) (lf 132507124990128) (lf 136353669906516))) (node (node (node (lf 2483200005) (lf 9298077853035035983936) (lf 2483200005) (lf 2483200005)) (node (lf 8781505959783715651726) (lf 9076428662987640897544) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12618104419007622332438) (lf 1139548161054703804)) (node (node (lf 918828892453707914) (lf 1130494775330652172) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968418967) (lf 6124994649384040972300) (lf 135801968418967) (lf 135801968418967)) (lf 942183) (lf 3244337)) (node (node (lf 153935386148872) (lf 747682760361295894) (lf 153935386148872) (lf 153935386148872)) (node (lf 16980091037) (lf 9002839851673342902292) (lf 16980091037) (lf 16980091037)) (lf 139104127639757) (lf 131951865233436)) (node (node (lf 11208532105) (lf 891813891691561016) (lf 11208532105) (lf 11208532105)) (node (lf 15772262603) (lf 1107986671322595384) (lf 15772262603) (lf 15772262603)) (lf 66528305913909) (lf 9297969746852769595420))) (node (node (node (lf 1543577607) (lf 136353669906516) (lf 1543577607) (lf 1543577607)) (node (lf 16174686381) (lf 7231799291609604079624) (lf 16174686381) (lf 16174686381)) (lf 16711852233) (lf 3195139)) (node (node (lf 82814444134824463330082835) (lf 1130538755796418572) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106115288719541) (lf 8781532961585907662860) (lf 106115288719541) (lf 106115288719541)) (lf 7315693637) (lf 3342661)) (node (node (lf 121506572181645) (lf 1107970730551590934) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575929) (lf 9076536757075279380502) (lf 4362575929) (lf 4362575929)) (lf 9298240007368015970476) (lf 109962840309806)) (node (node (lf 15772000427) (lf 1130533261996294212) (lf 15772000427) (lf 15772000427)) (node (lf 1062962225558880396) (lf 9076897092324469669996) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104664330421) (lf 8855256897381701435422))) (node (node (node (lf 11208417415) (lf 698139315229851656) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337364) (lf 7305793433487435923464) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1728667) (lf 3375385)) (node (node (lf 117110136348821) (lf 1130512367651176462) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 9076473702282449567758) (lf 1548467) (lf 1548467)) (lf 7449927719) (lf 3342691)) (node (node (lf 12886196380) (lf 882796796832153638) (lf 12886196380) (lf 12886196380)) (node (lf 1026937276964864197) (lf 9076861016248450646038) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 62129856946225) (lf 136351656640566)) (node (node (lf 97318390243469) (lf 1130538759688732742) (lf 97318390243469) (lf 97318390243469)) (lf 925793) (lf 1117028513516142806) (lf 7084369475098456277038)))) (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 1130538762373087342) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14295916693) (lf 16712114361)) (node (node (lf 24740957888523) (lf 1130534357481406472) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499191) (lf 639588119879991308) (lf 1499191) (lf 1499191)) (lf 794719) (lf 3162407)) (node (node (lf 963857191810515078) (lf 1130512368053829652) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 6493929535256949604372) (lf 4094074909) (lf 4094074909)) (lf 16040943819) (lf 3449251)) (node (node (lf 1324114369164140550) (lf 96767425970224) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 4899528713) (lf 9076861025044543668262) (lf 4899528713) (lf 4899528713)) (lf 111830139851395719213236274) (lf 136354475212896))) (node (node (node (lf 10000343173) (lf 9298239982621621616704) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622125) (lf 639585920856735752) (lf 35737416622125) (lf 35737416622125)) (lf 16577650887) (lf 8389599345)) (node (node (lf 3154370575) (lf 882790748511567884) (lf 3154370575) (lf 3154370575)) (node (lf 9076653869361651925142) (lf 675616916899020812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925349) (lf 3359035)) (node (node (lf 221203) (lf 1130504671606538262) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 891794097059708948) (lf 4228309039) (lf 4228309039)) (lf 132507057823949) (lf 100066161770526)) (node (node (lf 12416589989) (lf 1062950677531951160) (lf 12416589989) (lf 12416589989)) (node (lf 7315497029) (lf 9076689904751377694788) (lf 7315497029) (lf 7315497029)) (lf 112434528969722038816768052) (lf 100066027552796))) (node (node (node (lf 2617368583) (lf 136355548954736) (lf 2617368583) (lf 2617368583)) (node (lf 12282405043) (lf 8781325793804024987656) (lf 12282405043) (lf 12282405043)) (lf 136353804878024) (lf 3350935)) (node (node (lf 12013723795) (lf 1130485979371716622) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 8707754992490189996044) (lf 136902151184567) (lf 136902151184567)) (lf 6778560549) (lf 3244369)) (node (node (lf 10551960982613777399830) (lf 828752501791981604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575601) (lf 7305739397988488773654) (lf 12953575601) (lf 12953575601)) (lf 7584210991) (lf 1425454)) (node (node (lf 1417261) (lf 1130537660042870852) (lf 1417261) (lf 1417261)) (lf 614471) (lf 9150688575524852891828) (lf 131951999451166))) (node (node (node (lf 1122313) (lf 738675560167014408) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 9076680864566774104072) (lf 99517816152213) (lf 99517816152213)) (lf 6510321749) (lf 3522841)) (node (node (lf 954862087519248530) (lf 1071941932995690510) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564851) (lf 7231862345302922264590) (lf 1564851) (lf 1564851)) (lf 16577847527) (lf 3260777)) (node (node (lf 1351717) (lf 91269867831334) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 792723701350400036) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7584210993) (lf 116561118134336)) (node (node (lf 103915460010125) (lf 138004682096744) (lf 103915460010125) (lf 103915460010125)) (lf 5839167571) (lf 1117028512710705334) (lf 105564793733166)))) (node (node (node (node (lf 80273610948740) (lf 109963377180726) (lf 80273610948740) (lf 80273610948740)) (node (lf 131403384971407) (lf 5460866824533992112136) (lf 131403384971407) (lf 131403384971407)) (lf 14295802005) (lf 1007731)) (node (node (lf 95118293049483) (lf 1130538755527983112) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508503) (lf 6124985642184786214924) (lf 65424767508503) (lf 65424767508503)) (lf 778271) (lf 3309863)) (node (node (lf 7896026205551422750854) (lf 1130533258775068692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 675621314945531924) (lf 12953559213) (lf 12953559213)) (lf 68726792478797) (lf 3539325)) (node (node (lf 12282290311) (lf 1071953478740197424) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 9076861030542101807152) (lf 57729259970569) (lf 57729259970569)) (lf 16577880275) (lf 2031736))) (node (node (node (lf 11074117765) (lf 138551351017536) (lf 11074117765) (lf 11074117765)) (node (lf 1369155863667154990) (lf 6789068426640514777096) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 135804116066455) (lf 8389533761)) (node (node (lf 783713206178758790) (lf 85221547245580) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 6789149493632830849036) (lf 1515577) (lf 1515577)) (lf 1990891) (lf 3408193)) (node (node (lf 1269899) (lf 1130512368188047382) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 1107966880113295380) (lf 12953575599) (lf 12953575599)) (lf 132507057627309) (lf 98967589650476)) (node (node (lf 101166882275492) (lf 1130537659237564472) (lf 101166882275492) (lf 101166882275492)) (node (lf 130305886871749) (lf 9076861041537218084932) (lf 130305886871749) (lf 130305886871749)) (lf 139104664576213) (lf 7822320292945868685340))) (node (node (node (lf 4765048839) (lf 137998641618964) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 8707601867903835865096) (lf 16308953267) (lf 16308953267)) (lf 104576584825608356753915930) (lf 3227913)) (node (node (lf 1220629) (lf 747682759824424974) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 5534689832924518449166) (lf 16711622837) (lf 16711622837)) (lf 16443547845) (lf 3359063)) (node (node (lf 14966579351) (lf 90170356203556) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 882787997316579350) (lf 1613893) (lf 1613893)) (lf 131957436268774) (lf 112162266251316)) (node (node (lf 59926672416781) (lf 138001997692998) (lf 59926672416781) (lf 59926672416781)) (lf 909327) (lf 66528440148023) (lf 7527082324569524437036))) (node (node (node (lf 109960357789828) (lf 1130500272620437512) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 9076689871766028861448) (lf 101716973625493) (lf 101716973625493)) (lf 6241820701) (lf 3473693)) (node (node (lf 1237015) (lf 1130538755930636302) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 8781388847497343172622) (lf 1466539) (lf 1466539)) (lf 16577781927) (lf 3244397)) (node (node (lf 12148121765) (lf 1071947981182058534) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497927) (lf 882795693897973796) (lf 118210990497927) (lf 118210990497927)) (lf 925805) (lf 116561655005256)) (node (node (lf 8707709976289488486564) (lf 138005219033192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430134419) (lf 66528440393833) (lf 9150404814656219037748)))) (node (node (node (node (lf 2483101701) (lf 131953610063926) (lf 2483101701) (lf 2483101701)) (node (lf 131404458745999) (lf 6789032397843495747592) (lf 131404458745999) (lf 131404458745999)) (lf 1761367) (lf 8389566573)) (node (node (lf 112711552966797) (lf 698140415009931276) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 666609717644263436) (lf 101717107859607) (lf 101717107859607)) (lf 1843423) (lf 3457327)) (node (node (lf 3825377289) (lf 1130537656821645332) (lf 3825377289) (lf 3825377289)) (node (lf 12685058205) (lf 7305703368091958116372) (lf 12685058205) (lf 12685058205)) (lf 110016382146554406048989228) (lf 105563585773596)) (node (node (lf 127005875364007) (lf 1107982275759226928) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 891813888269008952) (lf 13490512009) (lf 13490512009)) (lf 2007157) (lf 95667980976156))) (node (node (node (lf 13221798021) (lf 136352864600136) (lf 13221798021) (lf 13221798021)) (node (lf 132503030849709) (lf 9076464691784659927048) (lf 132503030849709) (lf 132503030849709)) (lf 16711950551) (lf 8120967233)) (node (node (lf 95668115988614) (lf 1130534357749841932) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362543157) (lf 828739304229896204) (lf 4362543157) (lf 4362543157)) (lf 7852597349) (lf 3195205)) (node (node (lf 10478164998020038606868) (lf 1130533258909286422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 6789140491931134230550) (lf 12819226783) (lf 12819226783)) (lf 139104127393965) (lf 1409068)) (node (node (lf 101166882259080) (lf 1130512371275055172) (lf 101166882259080) (lf 101166882259080)) (node (lf 121509793800333) (lf 9076861042636729712710) (lf 121509793800333) (lf 121509793800333)) (lf 139104933028021) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 698134917183275016) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 7231952413996934955016) (lf 31339638464533) (lf 31339638464533)) (lf 2056415) (lf 3195149)) (node (node (lf 5704687637) (lf 1130504671069667342) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 6051207674188580175886) (lf 516147) (lf 516147)) (lf 7449944167) (lf 3539291)) (node (node (lf 12953313437) (lf 1107975678689460260) (lf 12953313437) (lf 12953313437)) (node (lf 11953940561512800755716) (lf 9076689879462610255894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 131957436235950) (lf 1474612)) (node (node (lf 97318390292621) (lf 1130534361642156102) (lf 97318390292621) (lf 97318390292621)) (lf 794701) (lf 136905775538359) (lf 7822338316140471222316))) (node (node (node (lf 9597722763) (lf 1130511267736879112) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 1107960283043528712) (lf 134702859460773) (lf 134702859460773)) (lf 15101305037) (lf 3440927)) (node (node (lf 30238650327059) (lf 747682760227078164) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056363) (lf 7305739393590442262542) (lf 2056363) (lf 2056363)) (lf 13282160193960349040712) (lf 3424627)) (node (node (lf 15369412773) (lf 1107976778201088038) (lf 15369412773) (lf 15369412773)) (node (lf 126457260597382) (lf 9002902910864219226148) (lf 126457260597382) (lf 126457260597382)) (lf 7584161841) (lf 136352864600136)) (node (node (lf 1433647) (lf 1130537662727225452) (lf 1433647) (lf 1433647)) (lf 46734814781461) (lf 66528440295481) (lf 7822320306140008218676))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116560312827956) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 25841409253391) (lf 1099009161364930670) (lf 25841409253391) (lf 25841409253391)) (lf 12544308438262509764628) (lf 16712130805)) (node (node (lf 13624500363) (lf 1062934733338279944) (lf 13624500363) (lf 13624500363)) (node (lf 9002839869819446395028) (lf 6051171644292049518604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16980353229) (lf 3260709)) (node (node (lf 100615985488007) (lf 882790749048438804) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575901) (lf 1107963581578412046) (lf 4362575901) (lf 4362575901)) (lf 16040960235) (lf 3252619)) (node (node (lf 1324087980348203014) (lf 1130511270421233712) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729259987013) (lf 891803992664358950) (lf 57729259987013) (lf 57729259987013)) (lf 16175186096) (lf 138552693194836))) (node (node (node (lf 4630683653) (lf 9150539929242110165056) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959783715618958) (lf 5534662808028219293704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12618104422856248573974) (lf 1139548161054572732)) (node (node (lf 7527046286980775231620) (lf 792718755963994124) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968320663) (lf 6789077436038792790028) (lf 135801968320663) (lf 135801968320663)) (lf 942187) (lf 3326257)) (node (node (lf 1269787) (lf 1130494776001740822) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 9076626827968315326484) (lf 4362592311) (lf 4362592311)) (lf 139104127639725) (lf 136349911810076)) (node (node (lf 12416589991) (lf 1130512370469748792) (lf 12416589991) (lf 12416589991)) (node (lf 13758980235) (lf 9076861034940148318264) (lf 13758980235) (lf 13758980235)) (lf 68727329169461) (lf 98966515908636))) (node (node (node (lf 2617319431) (lf 138552693194836) (lf 2617319431) (lf 2617319431)) (node (lf 16174817457) (lf 7305586267904576503816) (lf 16174817457) (lf 16174817457)) (lf 16711950537) (lf 3219847)) (node (node (lf 10134659219) (lf 698139315632504846) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 9002893890470824935436) (lf 12416639157) (lf 12416639157)) (lf 7315693605) (lf 3162439)) (node (node (lf 8117414155484147122316) (lf 1130538756467507222) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543153) (lf 7305658333195195957270) (lf 4362543153) (lf 4362543153)) (lf 9298226494919463764140) (lf 112161863598126)) (node (node (lf 11745452171) (lf 1071964473856475204) (lf 11745452171) (lf 11745452171)) (lf 1062970472097464460) (lf 9298276040563618513108) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 1130484879457419272) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740197) (lf 882780300735184904) (lf 101716973740197) (lf 101716973740197)) (lf 2056395) (lf 3408153)) (node (node (lf 117110136283269) (lf 85221681463310) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 6125057700878335901710) (lf 1548459) (lf 1548459)) (lf 7986798663) (lf 3178857)) (node (node (lf 15033680028) (lf 1130511269750145062) (lf 15033680028) (lf 15033680028)) (node (lf 954875284611965060) (lf 7305658340891777351716) (lf 954875284611965060) (lf 954875284611965060)) (lf 7584211049) (lf 138550679928886)) (node (node (lf 130304007577765) (lf 129752774836328) (lf 130304007577765) (lf 130304007577765)) (lf 7583932489) (lf 1117028513516142774) (lf 7379517380278345973806)))) (node (node (node (node (lf 1138823) (lf 138550545711156) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 1108019659154571380) (lf 97318524477583) (lf 97318524477583)) (lf 16443482325) (lf 136905708437688)) (node (node (lf 42334217805837) (lf 1098963530357309448) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 9076437672385918910476) (lf 31339772796967) (lf 31339772796967)) (lf 6510338079) (lf 3211559)) (node (node (lf 963870386419851410) (lf 85222084116500) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094009373) (lf 6789077440436839301140) (lf 4094009373) (lf 4094009373)) (lf 16040943787) (lf 3187075)) (node (node (lf 12282355879) (lf 138000521297968) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 7305793455477668479024) (lf 57729259986953) (lf 57729259986953)) (lf 16577896691) (lf 1835104))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (node (lf 62125695688749) (lf 8707502788712033533960) (lf 62125695688749) (lf 62125695688749)) (lf 14430036119) (lf 8389599329)) (node (node (lf 9961448981879698046982) (lf 1130511268005314572) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076626847213796245654) (lf 9076473701182937939980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990885) (lf 3473723)) (node (node (lf 1286299) (lf 882790749182656534) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 9002902902068126203924) (lf 4228309023) (lf 4228309023)) (lf 132507057823917) (lf 109961766567966)) (node (node (lf 11879620745) (lf 1130533261190987832) (lf 11879620745) (lf 11879620745)) (node (lf 5167947789) (lf 1062957271447568452) (lf 5167947789) (lf 5167947789)) (lf 112434676557187076642734132) (lf 7822284264148849655836))) (node (node (node (lf 4764852231) (lf 138554572243056) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 9002686722688942260232) (lf 12148170899) (lf 12148170899)) (lf 136354475983048) (lf 3449251)) (node (node (lf 14161207443) (lf 738668406630473742) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 1062926485121990668) (lf 16711622839) (lf 16711622839)) (lf 16443613413) (lf 3342673)) (node (node (lf 10551960982613777399822) (lf 882795697320525860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559225) (lf 828744801788035094) (lf 12953559225) (lf 12953559225)) (lf 7449960495) (lf 100067638165556)) (node (node (lf 24741897609229) (lf 1107993270875504708) (lf 24741897609229) (lf 24741897609229)) (lf 778311) (lf 9298262528114529304756) (lf 136350046027806))) (node (node (node (lf 1188989884648439812) (lf 747682759421771784) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702322573477) (lf 891787499989942280) (lf 134702322573477) (lf 134702322573477)) (lf 6510321693) (lf 3375389)) (node (node (lf 954862087049461892) (lf 1130534357884059662) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 7305649321597894688782) (lf 1564843) (lf 1564843)) (lf 16040911047) (lf 3309929)) (node (node (lf 1315106069726666756) (lf 137999850209318) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1630279) (lf 7305739405685070168100) (lf 1630279) (lf 1630279)) (lf 7584194665) (lf 136352327729216)) (node (node (lf 130304812884133) (lf 134150821412968) (lf 130304812884133) (lf 130304812884133)) (lf 7718232147) (lf 1112522164304265398) (lf 7084369478396991160372)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (node (lf 105015105872015) (lf 5534653800828964536328) (lf 105015105872015) (lf 105015105872015)) (lf 16443416725) (lf 2072827)) (node (node (lf 112710479093899) (lf 698136016963354636) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 6789068428839538032652) (lf 65424633159703) (lf 65424633159703)) (lf 15101321431) (lf 3326247)) (node (node (lf 1543675913) (lf 1071941933398343700) (lf 1543675913) (lf 1543675913)) (node (lf 12953559197) (lf 7305649324896429572116) (lf 12953559197) (lf 12953559197)) (lf 68726792478765) (lf 3383707)) (node (node (lf 15503646887) (lf 1130534360165761072) (lf 15503646887) (lf 15503646887)) (node (lf 7047028745) (lf 7305793459875714990136) (lf 7047028745) (lf 7047028745)) (lf 16577880243) (lf 2064508))) (node (node (node (lf 13221601413) (lf 8855355999663247949896) (lf 13221601413) (lf 13221601413)) (node (lf 1369155863667154988) (lf 7231790284410349322248) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 9076798001593970114710) (lf 8389402689)) (node (node (lf 86871016292486) (lf 137998105378828) (lf 86871016292486) (lf 86871016292486)) (node (lf 3825655861) (lf 7305703363693911605260) (lf 3825655861) (lf 3825655861)) (lf 133056612319460) (lf 3473729)) (node (node (lf 1286173) (lf 85222218334230) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 9076861015148939018260) (lf 12953575583) (lf 12953575583)) (lf 139104127590605) (lf 109962706092076)) (node (node (lf 96768164659336) (lf 1107986673805738040) (lf 96768164659336) (lf 96768164659336)) (node (lf 112713566560397) (lf 1062958370959196230) (lf 112713566560397) (lf 112713566560397)) (lf 139104664576181) (lf 109961632350236))) (node (node (node (lf 9597689991) (lf 96767426125872) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 7231871349203642138632) (lf 16308920467) (lf 16308920467)) (lf 1810635) (lf 3293449)) (node (node (lf 46731190509587) (lf 1130494775464869902) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711688377) (lf 6051198666989325418510) (lf 16711688377) (lf 16711688377)) (lf 16443547813) (lf 3424599)) (node (node (lf 12819095695) (lf 1062939682415673380) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 9076680872263355498518) (lf 46734412161093) (lf 46734412161093)) (lf 1080995317913796782) (lf 116560312827956)) (node (node (lf 33538124849165) (lf 1062958374113345606) (lf 33538124849165) (lf 33538124849165)) (lf 7449698375) (lf 13798705064518622167094) (lf 9150404810258172526636))) (node (node (node (lf 1138699) (lf 828747552714588168) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 1062924286098735112) (lf 134702591025317) (lf 134702591025317)) (lf 6241755165) (lf 3522845)) (node (node (lf 3691241495) (lf 698140415546802196) (lf 3691241495) (lf 3691241495)) (node (lf 1466523) (lf 9002749776382260445198) (lf 1466523) (lf 1466523)) (lf 15503777959) (lf 3309933)) (node (node (lf 11611185285) (lf 1130534359494672422) (lf 11611185285) (lf 11611185285)) (node (lf 127007083520135) (lf 891802893152731172) (lf 127007083520135) (lf 127007083520135)) (lf 7584194609) (lf 117661166649416)) (node (node (lf 8707655931444491223180) (lf 1071986464089030764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16309182611) (lf 66528440393785) (lf 7822284277342989189172)))) (node (node (node (node (lf 4630585349) (lf 9298276005921082507318) (lf 4630585349) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 7305541231908302716936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 65426780905495) (lf 114852565098911132447113276)) (node (node (lf 774704907278172292) (lf 1130485979237498892) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 8707529812508821061644) (lf 135802102669479) (lf 135802102669479)) (lf 1843421) (lf 3506479)) (node (node (lf 153933104447496) (lf 1107970730417373204) (lf 153933104447496) (lf 153933104447496)) (node (lf 16980091061) (lf 7231952420594004721684) (lf 16980091061) (lf 16980091061)) (lf 139104396091627) (lf 109961632350236)) (node (node (lf 1035927981531652230) (lf 1130538758212337712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 8781541992974418231352) (lf 13490495625) (lf 13490495625)) (lf 68727329415221) (lf 6715425576528734748700))) (node (node (node (lf 7231862348606289805445) (lf 131955086458956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953460911) (lf 6051207670890045292552) (lf 12953460911) (lf 12953460911)) (lf 16711868617) (lf 7584096321)) (node (node (lf 783713206178758790) (lf 1098963530625744908) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120639541) (lf 9002839847275296391180) (lf 8120639541) (lf 8120639541)) (lf 7047258181) (lf 3227973)) (node (node (lf 10478164998020038606860) (lf 1071941933532561430) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 864796144030826654) (lf 7231862349700968775702) (lf 864796144030826654) (lf 864796144030826654)) (lf 9298240007368016167116) (lf 98967723868206)) (node (node (lf 3154485291) (lf 107762542248004) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1108015258624950376) (lf 130305886822541) (lf 130305886822541)) (lf 136905641205941) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 1130480481410842632) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864357) (lf 7305739390291907379208) (lf 64325255864357) (lf 64325255864357)) (lf 1826971) (lf 3244301)) (node (node (lf 46732801187861) (lf 882790748645785614) (lf 46732801187861) (lf 46732801187861)) (node (lf 516139) (lf 6124994650483552600078) (lf 516139) (lf 516139)) (lf 7986815079) (lf 3318163)) (node (node (lf 15100797085) (lf 792724804284579878) (lf 15100797085) (lf 15100797085)) (node (lf 11953940565910847266820) (lf 1062931982680129558) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 131407344877742) (lf 105565330604086)) (node (node (lf 95119232770189) (lf 1098987171132375110) (lf 95119232770189) (lf 95119232770189)) (lf 925773) (lf 136905775440087) (lf 9298077842039919706156))) (node (node (node (lf 11476770955) (lf 891797947497889800) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 8781713103371979554824) (lf 134702322458773) (lf 134702322458773)) (lf 16980386013) (lf 3490079)) (node (node (lf 47832446984211) (lf 1130494775867523092) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056347) (lf 8781478919489890746382) (lf 2056347) (lf 2056347)) (lf 13282196222757368004680) (lf 3195253)) (node (node (lf 15369281669) (lf 1130538757541249062) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575462789254) (lf 1062939679261524004) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 132507192107185) (lf 1638472)) (node (node (lf 26941189349415) (lf 1108015258624950299) (lf 26941189349415) (lf 26941189349415)) (lf 51132995510293) (lf 8121131113) (lf 7822338320538517733428))))) (node (node (node (node (node (lf 1106053) (lf 9298239976024551850036) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 1130537662861443182) (lf 34637770711055) (lf 34637770711055)) (lf 14295916741) (lf 136905775554745)) (node (node (lf 7453250302387237781643) (lf 1130533257969762312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 6789041407241773760524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832738461) (lf 3309861)) (node (node (lf 118209782210711) (lf 1130511268542185492) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 9076861011850404134926) (lf 8389140541) (lf 8389140541)) (lf 15906726091) (lf 3277175)) (node (node (lf 1324114369164197927) (lf 891809493645049904) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 40136939708425) (lf 1062940778773151782) (lf 40136939708425) (lf 40136939708425)) (lf 16175169712) (lf 1736788))) (node (node (node (lf 4630814725) (lf 116561118134336) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 7231763262812585050120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14430134471) (lf 1139548160517701820)) (node (node (lf 918828892453707908) (lf 828747552983023628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7010591510958326464662) (lf 7231799293808627335180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1594336947366314084) (lf 3506485)) (node (node (lf 237595) (lf 792718756635082774) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 7305793440084505690132) (lf 4362592303) (lf 4362592303)) (lf 130307900154029) (lf 1277980)) (node (node (lf 11879637129) (lf 101165472481336) (lf 11879637129) (lf 11879637129)) (node (lf 128656552321162) (lf 891820485338775620) (lf 128656552321162) (lf 128656552321162)) (lf 112434676557187077582389332) (lf 7822239228152575868956))) (node (node (node (lf 4764803079) (lf 131955757547606) (lf 4764803079) (lf 4764803079)) (node (lf 1080969475564880044) (lf 675614717875765256) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 123159665344712) (lf 3293443)) (node (node (lf 12013707411) (lf 1130484879860072462) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 9076680866765797359628) (lf 136901614297269) (lf 136901614297269)) (lf 7852564549) (lf 3293511)) (node (node (lf 1302559) (lf 747687708499165220) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 9076590800270807924758) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9298240007367613317292) (lf 117659421818926)) (node (node (lf 15772016811) (lf 1130534361507938372) (lf 15772016811) (lf 15772016811)) (lf 8707854107422429315212) (lf 9298276040563618513076) (lf 105563719991326))) (node (node (node (lf 13356032135) (lf 698140414741495816) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740181) (lf 8707745983091911983112) (lf 101716973740181) (lf 101716973740181)) (lf 1663131) (lf 3424537)) (node (node (lf 810733704834072708) (lf 137998239596558) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548443) (lf 6493992582353198022670) (lf 1548443) (lf 1548443)) (lf 7986798631) (lf 3211625)) (node (node (lf 15033958558) (lf 891803996086911014) (lf 15033958558) (lf 15033958558)) (node (lf 1026932878649892996) (lf 747687705076613156) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7584211049) (lf 1490998)) (node (node (lf 103915728511117) (lf 138004547862632) (lf 103915728511117) (lf 103915728511117)) (lf 1513271053890715720) (lf 1117028513516011702) (lf 9150404811357684154414)))) (node (node (node (node (lf 1204359) (lf 9150449851752004452406) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 1130538762775740532) (lf 131403519221927) (lf 131403519221927)) (lf 14832803989) (lf 2056315)) (node (node (lf 9887797112474035109892) (lf 1130537656016338952) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772698647) (lf 5534689831825006821388) (lf 31339772698647) (lf 31339772698647)) (lf 778327) (lf 3227943)) (node (node (lf 963870385950048390) (lf 137998642249748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107741) (lf 7231799298206673846292) (lf 8389107741) (lf 8389107741)) (lf 15772246187) (lf 3219847)) (node (node (lf 11745419399) (lf 1062946279485440048) (lf 11745419399) (lf 11745419399)) (node (lf 7047028805) (lf 882802290967740464) (lf 7047028805) (lf 7047028805)) (lf 16443662547) (lf 1966192))) (node (node (node (lf 13221568645) (lf 9298276011418640646208) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446959) (lf 5534689829625983565832) (lf 62126769446959) (lf 62126769446959)) (lf 16577650839) (lf 8389599297)) (node (node (lf 96217938911371) (lf 891797947766325260) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 6125057699778824273932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925351) (lf 3350935)) (node (node (lf 1302683) (lf 1130511268676403222) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 1062930883168501780) (lf 4228243487) (lf 4228243487)) (lf 139104396091597) (lf 136350046027806)) (node (node (lf 12416491657) (lf 1071957876786708536) (lf 12416491657) (lf 12416491657)) (node (lf 7315496973) (lf 1098986069003403332) (lf 7315496973) (lf 7315496973)) (lf 139104933028083) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 138555109113976) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 9076473698983914684424) (lf 16308936883) (lf 16308936883)) (lf 136354475966664) (lf 3178761)) (node (node (lf 14161436819) (lf 738675560569667598) (lf 14161436819) (lf 14161436819)) (node (lf 12953526453) (lf 1107962482066784268) (lf 12953526453) (lf 12953526453)) (lf 15906676933) (lf 3424597)) (node (node (lf 10671546511) (lf 891802896575283236) (lf 10671546511) (lf 10671546511)) (node (lf 12953526449) (lf 9076626829067826954262) (lf 12953526449) (lf 12953526449)) (lf 132507192090799) (lf 105565196386356)) (node (node (lf 26941055082509) (lf 1130538759554515012) (lf 26941055082509) (lf 26941055082509)) (lf 909383) (lf 9298276040562678857908) (lf 138549069316126))) (node (node (node (lf 13490004103) (lf 1130494775062216712) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447589) (lf 8707754990291166740488) (lf 103916265447589) (lf 103916265447589)) (lf 6241820749) (lf 3391773)) (node (node (lf 7822230220957683957892) (lf 1098963530759962638) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 738668411193950222) (lf 1564827) (lf 1564827)) (lf 16040911015) (lf 3342697)) (node (node (lf 1315106070263537668) (lf 1062940781927301158) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 5839069255) (lf 828752498369429540) (lf 5839069255) (lf 5839069255)) (lf 7584194665) (lf 1572928)) (node (node (lf 130303739076749) (lf 138005084799080) (lf 130303739076749) (lf 130303739076749)) (lf 16309199059) (lf 2039929) (lf 7527091336166825705524)))) (node (node (node (node (lf 872488965) (lf 9298122883533751631926) (lf 872488965) (lf 872488965)) (node (lf 131404458746023) (lf 6051162634893771505672) (lf 131404458746023) (lf 131404458746023)) (lf 134704470204565) (lf 2056435)) (node (node (lf 95118293049477) (lf 1130481581190922252) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957911) (lf 7231790286609372577804) (lf 101717107957911) (lf 101717107957911)) (lf 15101321375) (lf 3375405)) (node (node (lf 3825393685) (lf 1130534358286712852) (lf 3825393685) (lf 3825393685)) (node (lf 16980123837) (lf 738671709728833556) (lf 16980123837) (lf 16980123837)) (lf 62129722466349) (lf 3244417)) (node (node (lf 15503515783) (lf 1098975076504469552) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 882806689014251576) (lf 13490512069) (lf 13490512069)) (lf 16309182643) (lf 7527046286976412385308))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (node (lf 11879702701) (lf 7305577260705321746440) (lf 11879702701) (lf 11879702701)) (lf 15101255893) (lf 8121098337)) (node (node (lf 95667109314694) (lf 1062934733606715404) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543159) (lf 7231952416195958210572) (lf 4362543159) (lf 4362543159)) (lf 1876069) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 137998776467478) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819292335) (lf 9076897043945958047764) (lf 12819292335) (lf 12819292335)) (lf 139104127590573) (lf 112161729380396)) (node (node (lf 101166211170440) (lf 1130538758749208632) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886871693) (lf 1098987168515031110) (lf 130305886871693) (lf 130305886871693)) (lf 139104933028069) (lf 9298113862040845713436))) (node (node (node (lf 10134560903) (lf 129752774959212) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177462849682) (lf 7305658325498614562824) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 2056413) (lf 3326217)) (node (node (lf 3557007381) (lf 792718756098211854) (lf 3557007381) (lf 3557007381)) (node (lf 1116998273120780468) (lf 666610817155891214) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 15369543845) (lf 3440987)) (node (node (lf 14966579343) (lf 1071946881670430756) (lf 14966579343) (lf 14966579343)) (node (lf 11953940565911115726917) (lf 891795196571336726) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1080995317913796782) (lf 136351522422836)) (node (node (lf 59926403915789) (lf 1130533262130511942) (lf 59926403915789) (lf 59926403915789)) (lf 7449665551) (lf 113038991888536552793096246) (lf 9298023798844391161900))) (node (node (node (lf 1006739467) (lf 1130504670667014152) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 1071931485487693832) (lf 134702591025301) (lf 134702591025301)) (lf 8389369885) (lf 3359007)) (node (node (lf 5838725143) (lf 1130485979774369812) (lf 5838725143) (lf 5838725143)) (node (lf 2056371) (lf 9076536752677232869390) (lf 2056371) (lf 2056371)) (lf 1108016365720617126) (lf 3285391)) (node (node (lf 15369347237) (lf 1098969578946330662) (lf 15369347237) (lf 15369347237)) (node (lf 126458200129735) (lf 8707755005684329529380) (lf 126458200129735) (lf 126458200129735)) (lf 925801) (lf 123158724870216)) (node (node (lf 8707709976289488486540) (lf 1130534364192292972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1089988771796639890) (lf 8121147497) (lf 9150449850652492824628)))) (node (node (node (node (lf 2483134469) (lf 136351656640566) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 630578721601978376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12617996332616565440534) (lf 139104664527037)) (node (node (lf 918820095354028164) (lf 738675560435449868) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669463) (lf 9002677717688710758412) (lf 135802102669463) (lf 135802102669463)) (lf 843877) (lf 3178801)) (node (node (lf 153935386165268) (lf 1130538756333289492) (lf 153935386165268) (lf 153935386165268)) (node (lf 12684992669) (lf 7305739396888977145876) (lf 12684992669) (lf 12684992669)) (lf 132507057873101) (lf 112160655638556)) (node (node (lf 11879637157) (lf 882806692436803640) (lf 11879637157) (lf 11879637157)) (node (lf 110514207752328) (lf 9076689898154307928120) (lf 110514207752328) (lf 110514207752328)) (lf 68727597867093) (lf 7084360458003596869660))) (node (node (node (lf 1105927) (lf 9298276018015710412876) (lf 1105927) (lf 1105927)) (node (lf 16174686383) (lf 6124994647185017716744) (lf 16174686383) (lf 16174686383)) (lf 15101239497) (lf 1729450434685173856)) (node (node (lf 1204243) (lf 1130537656284774412) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 9076626823570268815372) (lf 8120705081) (lf 8120705081)) (lf 7047258149) (lf 3260741)) (node (node (lf 10537312397) (lf 1130534358420930582) (lf 10537312397) (lf 10537312397)) (node (lf 1581121) (lf 7305649325995941199894) (lf 1581121) (lf 1581121)) (lf 9298240007368016167084) (lf 100067235512366)) (node (node (lf 11745468587) (lf 138001863475268) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464516) (lf 1108019656671527016) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 136905641074869) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 698136016694919176) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 828737105206640648) (lf 64325255864341) (lf 64325255864341)) (lf 1728715) (lf 3162383)) (node (node (lf 99516339626131) (lf 1130511268139532302) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 6789077437138304417806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7047274567) (lf 3514795)) (node (node (lf 15101075615) (lf 1130500274633703462) (lf 15101075615) (lf 15101075615)) (node (lf 11953940565911115702276) (lf 1098960780235964438) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1974385) (lf 109963377180726)) (node (node (lf 130303739125925) (lf 1130537660177088582) (lf 130303739125925) (lf 130303739125925)) (lf 794697) (lf 136905775440055) (lf 136350985551916))) (node (node (node (lf 13624254603) (lf 1130512367248523272) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 9003074032256896827400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101304989) (lf 3178789)) (node (node (lf 47832447049751) (lf 792718756500865044) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 9076626824669780443150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 13282196226605860044872) (lf 3277173)) (node (node (lf 1026919682631049348) (lf 828759098861748272) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 1098968476817358884) (lf 126458200121478) (lf 126458200121478)) (lf 16175186156) (lf 136353133035596)) (node (node (lf 26941189316623) (lf 1108015261108060268) (lf 26941189316623) (lf 26941189316623)) (lf 64327135043605) (lf 8121131065) (lf 112162266251316))))))
set_option maxRecDepth 524288 in
private def p24527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc2698c2a5021d34be0158c429a5b00ac695c05900e534a60178d2780aa01ca62ac009016d1b56100856918a91b2636386dd0dda1aee2bc84fa87f7009434686950e1e1abc35d86c907f5108601286e70dca1c3c38686bb0d8a0fee1ad835d06e20ff41fd848f0742114c36a84209a4b17ec62f8ccd98a613f2616c0571859301e3028c06822313c408846078c0e3332359c6b3068d0a26279829d0511348e61f84691a4303341fb4d1f8aca13ea68ec4e119b9346e18e82fe980b0cfc6024d1983f6332a36ac6d50e161b5a68bc39706f534562708cb89a2701841bf4d11897a136c2b484fa9a1f15e427f4d0d8976342e2fe8c82999b16342698ccc9a1313d460f4d0780ce2fba682cbd9190531d632b8c7509f5340e63a86569a0312e42b884fa99ff1a5425386af0dc533f6205846899f70194219837c99f30e041bd4cf7867e058a378c70f0de133d626383ff0b55197e386865e8a37074c26183b10a3533ce34f823099e302f40fd823099df0e0403947038d2a16ac357870299db053c0854715805e01ca355c7150d560b7a3eec61b0fb933ae2c685e2889f10542274ce9805601ca673c6950d5e1c242ea4ce5831208cc34fc69f0d15338e172821c99c300a40394bfb97f602ca66fc49f19bb0a3c0c543bb806a0eea138c2cf02c5099e138826705fd146e281851a99b704fc04f4cd9852a139465e8ca5994a1b1a66bc14f18c10eee1de8366876b0eec1da846899ab07ec05b4cd381020722668c59105fd1b860a78c768d831c3c37084a68c9319243604ccf807231c2666c41704ee172a665c07b016d076e018813f00fa076c04e4cc9808a317e2738c5e998f00741ae4cc58836330e145810e998316342f24c5798ae1aea65fc4e7052a062a65ec4e9031532ee1a28232997307fc0c445e989d2062c1b8828b083617a265bc13f196b00c405346ef8dde1a52659c00709a632c62088368995f04fc656c007001e32ae20980e883cf079c0ed82fe995303e41b84ca7800e003c20a827701d9329636e8692994712e427e4ca189d617b464fc4b30ab9327662286e4993708040c44c998966171264bc14f021932560338bf69927163426984b49923134c2088c4c991f0a542e746ef8d5e1bbc27c44e589ca10741b846558dba1952157c4f100b60df2156c2ad05d60aba646c02918d5322e0fd80ba99130a440c58c5309fd321e005800702113216003810a8b9f1384027818a8513163430385e881cb05e4072828585120b8c142411188560dda086c111001e04322e4c0c501cd151e2e784ad0b91150e2a384ab0a851a6637c86989907137c27e4c8189ae05fa63fc2a5053e06ca63ec5050aa931ee03d809c98f30cdc1534c77818a042a63ac6af0ddd2f562678bd498e7007c0eb816c98e3031407640e381c60a0a637c58718db14142a24c6b80f60282634c0c500f6004a2f5c58d0b95179e2f384b10bd5319e279819c98cb01ec04f4c63826604b404f46fd8e1e1bf2630c07b016907060e0801298bf0a440c54c5d80a60dc2342c6850dff1bdc37f4c5b807203a262cc4ef096931262ac864e8f0b0e2c62447598f0a1d642cf87548f0b16842d187848d0301b43408c578e1e1942351c7050d45315627d818918a71564372469f8e1a1a7a624cc4900da1c343274c29801e30a2628c395071221fa627c1bf04391b3e38586ce989b0e740178368989712d430b859308d1312634586c50316174c1b84c47803e009c54b4c458e1a1b12621c05700e530fe30b8c3e988312f41c7835a987f163c2344c3d84b612fc011816e8b87170c31240a7818a03a2051c0a30012029a61dc129065a03d40a5414d82520cbc055814c98731084326867a8c4f121431340f18c2a1894313858d099a12d2075c0eb001603c2322c03906c9190e00286450c8530de28583a6986b019461a46678e16199a61ac43317e130ce2b484db09fd30c625f816c985f136c2b284fe985b053c615c10b1853004405a4c2782ce11fc0b14c0180023002612c25305fd308e12582a8983b053c60e80b2984300e40764c1f885a0dfa60ec0110215306e18e832102fd306638686e4982f031408746a98dee1aa2380c03b00251926324870091d723b44758468982b302c3734c1389ae00ec1b34c118dba1b02607c14f021200440594c0d82b6091a5edc5fb17b5302e38786809813053c05c4c078b1a17a2602c25905ad300e06382fe97f3031401b827d01d91a260a78bf88c97192c34440878266021a600c4bd09fa2ffe5ec835c97fb13b427a821e97f700440894bf9816a00440844bf789ea0dea5fac0cb02112fce062810897e313c41bf4bef89ea0dfa5f6c4f503392fae18983508cbb1c1432e46f38e0a1bca5f4c58d0b892f9e23d83c08e2f1c1438b4be588fa2f8e18e8be18c2a189a5efc70f0d751b4e38a86d28c9b193436a4bdd847a0d425edc001097a0d6c27e8bd98d761c3c3734bd7825e04cc05a4bd58a0a14fa5e9c1bf043d14e60df853902ee07ca5e8c4b10966154a5e7c4a90956154a5e6c4eb0bc92f2e0df81f68e230e9423446b38d6619be388866e979305cc18c81f0978f0fac210477f837e0c6417f46b181561cb22adc4d306d11566386868a81771564257855a817302e400680ba8d371be434d46778d621c5433b467d8dbe19f239cc739011a1dfa5e2c3a3077d) (q (ReplayFast.packedGroup 6 0xe6c6ad41418362039403780710702050446888cd15b62b945778ae909c20e6c5768d490ec22a141ce8aeb097a1b64656828b021e043400880c515aa0fec210818916e613f40fd8c0c8ec306c4574839b15da13841c0839d15d612f45b786d90d722f7c57b85590dce06245b981fb0e0e157c2b784eb18fa2bc20f3c3f9196d050607281410ef606c4037838107322fc459c41418362039403780710702050414c8d5916fe2d943b08c890096079c087828b1aba062a0f3c04b002204c406580c51aba062c145810d0c060f444a88b71162a12f401284fd0dce05445ef81e706b60ea40504c0d8bde157c2b785e7170207a4606809c9abb156437283d11ab72dc42bb8d0e9ab30e740724cd988f60efa656c60303f10506072806f05322dfc1ce8cad02822d961e88b64995b0f44558414180ee012c3b083d116e200840a04c8987a22db25bfc3d116e91cae2828c928e1f1bb43954299873603920a0cb6f0d721564002818b017e330a072c0e502820a643878adb00b21bdc57681a9034e2bbc5748ae709be15ec5b986e70dd22f7c3308ce1150a2dbc575802f022e2b54209844706ca2dee24c83a907cd2dce27d8d0f09761dd65758c9115e91c3e072814105321dd402c86f70352069c1e8870e962f12ec30084fc8e1f2dd43828b6d162e00ac6708ab10e1e1ddc37386e917be19841f38499088e104c5b88b6f80422dca3bbc6030a011dd602c86f70ef51cb6198844d86a20b8c15342af898e0d7214cc77715ca0abc0d980e515b605046a98aed0b862bdc56d87750df203dc16682990e5a11343afc49b02b10abe3bb8aef01ca050456d8ae5055e2bb402781b115d2347414785590ebe1c1a5b5c41306d10abe027805b055e337c57b8af30ace1b7c0d88ae88eef354c0a0877707a22dd45b2870516d2138468a85590dca343c27d8b71097632445bd4b6789762cfe2bb84fa8eef354c0a080e503621dec02483d116f22dd45b28b6d1a3a0a3c2ac875f8dca1dd43af80f7055a1cb42758339054e056412984970bc61ddc2f783e30a012c5e5b6811716291dee1e88b3e8e5715dc28046f98eea03e43af414182821be457280590dee336237cc0e502822b6c66c8aef1912016c1578cdf09c2324457b8af315ea0a542f9856709761bbc2e741418282016437b8715162d16b617082b08983130430d85ac8283354c39580e50ef605040d8804916d62c5c64886f903fe1d840c485590dca0f841e88b75097617f427c476189c213a45ba472b96ca0e245b341419aa62c5c648802f01ca050403946f996fe0e245bd414196de1dec1478b170df2104c6568141088e05743b0872a8df32dbc08b86f88283003c2098cad01da050412582808ec303dc3b04b41805e350259ec49f06b52cee33086bc96732d0459d8b3d16862ce425e804b0db1355e37285018a02127c27f4b7987a60f445bc4d55882e156a6a9c05b06f11b7e2fd86de9aa309540684d4f874a021a698c94f12a211a23bdcb4107122cfa3b9c2f305611d461d6835a81cb310c014802f002a002c02b810f051634c46a780e515de2bb45428aeb09be2dcc35c8bdf0ab21b9c65e8d0f15ca15ec0d38ae681cb353c02b8c43005e00a4005810f1a6200ac1e8801516ea2ac45b88b1500ee0eb45b986bd0cba023c06b80d90ea21dcc162824b04fe03945b683110b7e1da415f877a9a9f015c1bc4d4d97b2343a69ecc531a1d34c61bc8b17962e2dd41c78b7097ff343c25e802517fd34560258d149a4b13840c44d0f897a13ea66fc4ed06f92dbe5b7838916d93366577838915d932962f984f896d72da41c48b6a99132bbc1c78aea983b329465e4c0f868a0b025b9c3ad18812c5e1c4838316e51e1625d86010a011c3e1d483ad075e2dc45bb870d899e0d9a385cbd10bc51c1e1e883cf15e51c165b4857b16e91bee145810c8df32c5c1c48b148def13d41be45e980a617a2371c4e70f091b7e2708c888dbb00c469e46d589c21b5236dc4e11a1d1b662708d248daf017460746cb80ba3072344c05d0d111ade0318d308d5f010468a451b8ac6146a30ec045197118460278cde8b87014c66c413b8c2a170a093c1270275052e308861c827b049c09e4137824e04da09cc127027104a6094814a829304a40a44539846e14e2061c6b7018519d635b86748cd71adc33546698dbe19a2352c6af0d49195e35786568c8f1b7432346c78dba1b1a03cc6f900f1162e385858a8d5b1bdc38346618e0a1b2a32dc70f0cb5001638680048b171bec2c544a78dc6129a229c6db08a5196636b84528c831b6422942df8d5a0b7a061c661018501e632c8078800b190400246478c8e00126a5c4ed06ed32f60298cbc98e713146394c478046311a313c6150c4d0536249814c81a304c406845998c2e16620a2c12d0289189630a86248c47185431146218c2a18820acc12f02b118a630a862899f713c467d4bed80ce2fb26a4c04d00a62b926a3c2f305da0aa26a2c107031a02e26a1c55f0aa5333602b871483f31384666818a83eb07d417281f89a83016c0394d3f80b60dea69ec13f01ce34ee008809c9a7313b41bd4d37873610ac1574cc58a0a14f260cc4df198a306464143bb899e0eea362c4df19061a2e372870d0d161b14654818a9a6b14142ae4d31818a34c2699c25901d91a563578694998b1a2c362818b198a) (ReplayFast.packedGroup 6 0x2dfe264816e8ea3132c3a84b7b80ba332a5bcc14f16c52d96271804504122bbe0368c4903112b9608a8b6292a303f45408119022a2e941398b3484b712640b440fd81fa096c5dd805b0736338212dc25b09be2ef212dcbbd12a22e4c577825b00b201545c58b071a2a15643728b6c84b703f4014807315de03f44a88b93073a2ecc5b68ae50dca2e2c2ac805307a2062468c8b0681fb096c5d2895117262b445b28b63035e06a45c08bbd1716073c00f84e1009e30c433f855919722c1c02a8b7907020e6c07e8bba96f3096c5d281a9171625445c98b6516c6013c5de84e1035e2e04568801f039e30c433f855919722c1c02a818903f62dce62a807296db15ec1c484fa96cb2b4412d8ba512a22e4c0d781a917022ef45c584bf039e138438a868318161a8c373857b09f608c41c0838904022eec5e0842d1a952bb61ad8bd909f5096e12d860317792b961c78951172615ec3828ae484b7096c5de4715803e073c0b64421809e337212dc9511726096c5c584e108422eec02d839b15da2bbc27c86e50ab21c540278b63167310b46a94aef897a12ec5d98c9117851c56270818904022bba210c25b171613844a88b9300a610845d98c91073a2f0c25d87150ab21b943bdc57909f1108612d8b8b00a613844fe8a01097a0e1464181f9051e2d8c21080571832031459a425b977a096c1c0839b073a2eec5d9877b15cb2b444a88b930af6137c1e88b0715ca068c5c04ad58d9e196212dc1a317022b5412d8d2d16692b565de8d2b005e00b45d98b81097a016459c8ad517ee2eea59cc027070a05bc60a8c8295ab0e041cd839d17762ecc641802715aa1b9a57bc4a906f52bd660586e709f52bce361864b02dd2bc602984e919352bb62b48aee95b700b4039495192a22b6a574c16f170125460d88ba515da254459a81ad177a2e042708c3d097e2ba238ac7151a3a015c5b14aef9a722f02576c381177a0e241c78bbb16822eca4a8c9511776016c1cd8ce892a32544575c3d1160d2b56605816e92a32ef45768bb3071e2bb45d98bbd15d6254456a4aed873a34a2575c4e115b52b5602a8073034e2ef45c58ad515d62b44008805507362eec5b7878b0d712bae56a8ad1035a2e0400f84bf03622e945b786c30c9630f40b78b3504b209745e1841501d92ba660586e70c0613f2573c01101d92b56014807b15aa069c0d68b8b170213845738bb3071e2b92573c05519de12fc270805509f61b943c58bbb073201ca572c027097e13ec3738bdf18160d6c0b683a90396323256dc1a717152b5602a85670af62f045c98a858422332a4a8c02915a215dc3824455804e0d740b783f91a6502fe27080be87930e041cb8bb30ace343a1e1c3c308aa0f22468c5590f1632f40088cc281fb13a40298559188a1e2c65e837100ea03f4002478b89d2014c2ac8cd503111dee25e8d0516dd1d8610c870789de0672382cd4d16dd1aa619c82aa8b2b0fd42ca80d0881f103c67e450987f20a6612c80ea81cb13cc07241418b5e12d2072c2a5180d01260a0804901ca0a64576850915b601441c081a9034e01c45778ae915ce137c2bd8b73073a1b9c37286e915d62f7c6228661097a2dbc2728a8515ee180c3c5811715aa04fc07580e9049a004466d809d07520c641f3828109321814224450982820a64576804900b203941c081a9034e01c45778ae915ce137c2bd8b730dce1ba43758bdf0d461aa41ce8aeb097a2dbc54287070c061e2c65b8ad5004a2ffc62083a901b614240fd818d0462043c0e5801101411426277819d0516303a0a0c3d1028107860f085090ec10f361988350858315ec2804141809206a40728141079a0e6c02480590702234427781a716d21c143bd85010dce2f7c5b78ab100520e0428086e717be1ba43518b6d097a1e2c160828b15ca0672160c3810a021b9c5ef8b6f15621bac35486e90cc22bc458a813f01d603a412c80110582336c19f89508f170e041fc843f08860d5c1ed878a95e30e0428086eb0d521b9c5ef84bd004a0d741a280db05812b960fd8cba92a32dec0b448d197de2de2466c41706d51dee3018b6c8eeb14343b0c07d03911c2e18a83110b911906275870a8bd3058c613814488f30eac62043cd87360f321fec47d0c410fee02b8c76879713b41bf4297852e043a0fec04f1a39012607280490ec101e623c846880930124072838100f20f2c2f781fd15ca2b9c02784e10af60e6c57685c315ee0e7457584bd1a1e1b543728af30ab2311427585e90b1a17f457a43cd873a2dc21e5c38107361dd45728aed009e0fec362407980920394037838100f20e6c0fe88d1119a2b6c5728ae715da13842bd8d49073a2bac25e8d0f0dca15646228cbd06e20a2c2e98c1708422b520fec0e500920e6c5b2838109c20f443828b691a2a0e742ac8b710dca343a05fcd150af634f203cc06f07020e6c3ba88d1119a2b6c5728ae715da13842bd8d490a021b9c3728bdf0ab2311465e818906e20a2c0fe83cb079a305c0878ad5017e0e745758b6f004a2ffc32183fd07d601e4320477596ca1dd41e88b688eeb34542bd85591aad012607280490ec32bbc1e8814187362dd2024c141036203941c0804915ca2ba4027828f195a0fee25d84bd0ee901260a080e500920e6c5b2404983620e74024839b191101262708049070234742ac86e507a2))) (q (ReplayFast.packedGroup 6 0x1745b1805f171603f4540838d008e1b1408a8b35194e17f45e1426b84d62cd20c0c0fd15022ef40e68bbb071a137c023808f0a922b442e486111716060433f8559188a32f41b8841b01f223445b1461181fa2a04023838d0b922e4c04781db0ec208640d28ba502322d8c6a286ca8b93006c3408c9a8a9303f40b5808f0a92076a0e6c16b011e076c07e8061039a2b442a4c07b150a06d410c80b685bf03f454081d5808601b20e6cbbd03b613b4047806119f203f4540801b02d607341148c9b037606d434387610caa0a6c036804316c507360ed84ed011e018467c80fd1502006c5c981cd0d0e19540ea8ba5034a2e2c123c04500d90756047806103b613b41bf80fd150204642168b62839b076c0478b9309da018467c8181171606945d2808f03b601843b084ed06fe03f45408d4517ed06065de80fd1502006c61881cd03aa072c25f816f03b6023c5c9821102d602a42a489fd1402060427081b70492156437284fb0abe0d3c123424989c20114692818b04920cac105869b05bd142627084bf0d7510a60308d38855f10b45724207829e044a0a1c3ff055d023e047869701fa2a045838041040e2ecc00e806d0caa1bb4327855902862e2c2848cb903162e4c1458bbd097a13f42f78429069e0b5a214c08f0d2e03f45408b070082081c5d9801d00da1944605842904b209cc574450982862e2c2708bbc88ab0194216810e811f2e9422a869701fa2a045838041040e2ecc00e806d0ca2196c2148135027e2b4403b83ad011d115634b80fd15022c1c020820717660074036865118162f7c2148455006e2e04265835d0a1205ba22ac69701fa2a045838041040e2ecc00e806d0ca2302c5ef84290b9204645b180c5014e11541fc8b8106ba09f42638bc28b931a5c07e8a81160e01041038bb3003a01b432785590ca22f7c2148143171603ac2e483f916c618441ae469781fa2a045bf820782862e2c07e8a81160e01044fe8a01167e2ef45018b81003627fc102c4bf0036138402086510c9e302c2ac8c3102de1abc692818b04920c2410282070d561a5c0ec4a03885200e458384d716d6280a613cbc304fa105c5f7c17f06d6026c0754b3f977a10a401c8b3f1aaa2f0c25d80fd15022c1c03b80170082104c1b4836509ae0ea45c08bef0ca227fa5f7c0fd1502005c32d8c0b011e05bc09a8298967f2c1c1cb8a0387a22eea214cb3501fa2a045f78b35177a280c5c981431716138407e8a8100322c1c020842900da19543768b3f097e06ac5c04aeb89ae309a501c143171603f45408019160e010468a86930caa27fe1ca806c8287050c5de4455899611522c8c2ff0697164412b414381fa2a0466a8bb3003a076c2778aeb1776019c67c84bd160e0104036865117be0d6c1d4835d07f2302c50189ff075a2b441bf8c37069610b45b1811519ae050c59a4cd781fa2a0408a8119166a2e9407581a104b22ba266ac1db09de2bac5dd80671a2d2dae1cb8b6a99870074658c06d0caa1bb4656c5791a1d326e25f871498ab135c01d836a986f01fc61b4c1989be0e3400d8bc1897e2542286c50d03911dde2af87768dbb02ec0ed43c9896612ac2e541db995a30645b186dd03b62b445e08bbd09b603f454086ed0caa3224583805d193603f454081db15a21b74376865519122c1c3728bc1177a0f245c08af518aa2e4a57ac4bf09b615a457a8714995b2f0436e8bbd07922e0425f84db1a3d322600b804100d90f265e08bbd0aca322432a86ed0dba2f045de84db1a1e13ec5d984b7097600ec5e183cf08222eec1e48368991330645b186dd03b62b445e08bbd09b603f45408c89007e326e022804717162eec2b387051766323621683970ded322636e80fd1502076c5688c75802e01b262acc1916c62f045de84db0ab21a24604828b041a062c5c54c198dba03f454081db15a2005c021806d18322e0407e8a8100861b740ed8ad117822ef426d86510caa2f7c37683cf16f22dbc5dd84b709762ecc5e1803b079232c2613c03b06d1306607e8a8100861b740ed8ad117822ef425f8b79802e136c2b3895198ea01b236ecbbd085303f41ca8a80869710a4213846883b72ef407e8a81072a076a0eec3a906b5076e5de81db170212fc5e084db0696077432a86ed1a3d0d2e07e8a81007e010c0208b6319ae2c1a0eec1dd04f303f40368a8083b7076c58383d31781076e0ed8b3518322eec0308c6104d703f4540811516f1076e07e8a81006630645dd81db160e018403d8013018a2d8c02181dd00da193c2ac8bbd016e07ec6928119171606845d241db8066077413581db172509ae07e8a8100822f045de84db0ad2080c03686530caa1a8c37682311a1e13ec0e58bb30976320413e8bc283b7280c4ff81e3027e076c36e827904d6254417f8b63069605440b142098412349227fc3970ef1077660c8bbb17820f4c583807b00c202dc0fd8c2701fa2a0400c8b35003a2ecc00d8b8118322eec26b8bc107a62c1c03d80610e02031c05b8c6106762ef42b3801509b6280c4ff84fb09fe12ec2f78bc3082e09f42a3817f0642077417f4c2781fa2a0400e8bb300022ef437285591a4a2e2c27a8d1681cf09cc0734c19879e2f02607c0391aa930362648714980f138c64d4bff88360dfa5bfc3911765097612e8b7e97ef04645b14bf189960d6a5f7c11b1749) (q (ReplayFast.packedGroup 6 0x5c60ba85408007335411a898f114a05c44c1803b1292075c0178871002a31cc34186870cba19544c583af072a0244001806c82e308d4452898f19aa130c1d8817103ae25240168871002a0d7c1ad86b90ab200dc47f802d10e204c409781150236249c4bf8c8702160684145842d12ba32f44c3435f8726262a0b8c45908ce0d4c1e38235114a263c1d88cd505ce0be40fb8171005a00dc43888ff06be046c4bf435f86be23fc13a8d050fa50d7e47f835308b2118c4cb84190fb505c622c846706a60f1c11a88a5131e0ec42618cd5002a0b9c17c81f7129205c401e81bb06be09dc31487dd132d0d7e1d884c3025a03ac1fc835f0d86192c6394171929204b43cb8015005623fc06b812d02e21a1c608851b06bd08d611a82e705f207dc66a89211382346c442802d194e116423383c7116e0eb439b4d1f85be1a1c60887509a372f5c11a8cd51242270445b89e5072623a4644865112972f7c5b74921802a00ec0178039194e25544428911022a24e44f28c310cfe1564098812f0236321c08589ab051610b414d89d5197a25ba28dc0d90f2d131603b8090846b0b9c17c81f719aa08d426281d31241131600a885b005e00b44558ca7113e22cc6188687182211e211ac51b19aa252c68d88af116608d42b884ed002a04c4099870111560e4c25c847917be1b9c27d84dd06fe10ac4604235929615d466a8015025a04bc653889f098a347c34186a319ee08d268dc94b19aa005468d88b29a3f329c0b6889e9a3b2f5c4724d1b808e15c425c838d09be254268cc3b107260d6a68bc381072a10a44e840bd91c202f44b34d05825a035c3cb4cfd86b6315c03647db87fe1f6a67cc133025e02f610c80bc9297074c17382f903ee24862338459078a0ebc39b46a198161a8228dc2f905de146c5eb82228deb0a6c643469f826204bc08d81151296248414d81088ac7340c036451b8a36329c17382f903ee1cea28dc2e705f207dc233813108b204cc38083c70a36271445c83b103a61cda28dc45908ce04cc0988701078e335417382f903ee158c01b802d026604c4380801502f233e40e9851b10f2241437a89630402138c02282310d3e062237ac13302621c040d0811b133d146e0e9812d0762130c28d87970fa61bd4608835b06be03744318393121933e6099812f017a0f4c44a4ca799f2329c45b4cf9839e074c4aa4cef99de080c0ff897299df119c22e845908c6234c10088ea99bb04cc09780bc99b7258c0ff88dc99af31240364cb1808e137c6584cd5826204cc0094ca783a2227a0a4c0f7029104ee240831d027530de046813c984f147c29584b497f70c8c2448b7f17c216bc5d94bf78c32142c2344bef88da1b825e1c19503692ef613e8224977707141114bb38a52147425a45c18b6a170425a4ba5896212a42e54b9389a6303c1b4809902892e2e1c1839114b9120e24185b916fd2e0628383a696ff0c8c3124b6387d6100a568c48915a10bb6181822b16c5089626a817e84430894176822096c706f40ec4b45831a0ab259fc47d17c12cd61f980d0960f02340ec469d99f61bdc154467d8536018c5f9420b841619f434e4ae989aa13443144ae5837a08b40ec4ad186462f82542c5bb0c4905ae0b581b48a4314b429084b493fb0c844fe4a8182e609fa52bc4cf06d1280e23e862493fb11f44fe4a018cea1b424fec53117c11c5627585e28e1f13c41bb46e181ae049a204c40908d11b761d384688d8b19bc33246bb831a0872355c06506f11a6e34d86ab00a6014451f46ab8d36295c0278a448d37010c022804716890b7e2658714855f0314380427989d206220edc5cb0b8a092c68d41cd8d021c520c0c1fb051603f620d826a811f023c0ed80fd1502060401f8043008a011c5b18b8b177613bc10c8bed1a8a0dfa0c0c1cd1776060459a81db09da023c03080fd15020abc1bf418181fa2a040e68bbb04f206045688017177a076c276808f00c233e403686550e1d06060ed808f08521aac0c08b81006e023c030807b002603145b181db177a13b467c80fd1502007425e82df0caa1bb434d4279977a17bc13c8603174909e60c08b81006e2ef40e68bbb03b613b4047806119f203f454081a1035609cc5c58b9309c21aec37286e90dda1564351865503160a2c16b833f0af209e400e8bb31902072c11a46bb977a06045c081a1171613840d58b93039a2eec2bd8bbd03b613b4047806119f210a468786ab872e2eca063c0c704ad1a6e5de81db09da023c0308cf909fa1404270855f1716086436e41cd81fa2a0434d8015003a006400b8bb3166a2b443558bbd09be03f4540838d0d36005400e8bb300322cd400b8ad10d760dc4372855903991aae0c08b8109ae03f45408bbd071a137c35546bb83022e0426b80fd15022ef41c684df0d8e1bb4355c6ab04e6104c5f746ab83022e0426b8bbd174a2c5c613469b81fa2a045de838d09be09e43278559188a07341b846978bde14022a4c05f0ec109ae0a7805d17f5073620d81811702023c07e8a81039a15245b1826b03422e9408d86e1166909ae0478b8b197a0a2c0868c1704d5152607e8a81023203e45d28cbd03422e2a0e6c08f00be01745c58b6301f232f20c0cbbd011e03f40b584bf039a2eec0c0805f0a9206da308c4bf003619443278c0b0ab230c40b78d25061206f41244549811e) (ReplayFast.packedGroup 6 0x7fc17780a905f2087442d803f025a04bc44084e11a2a1a3c3518745110a1ec467b8ce48f63157c2b4888909da31f23a2c1d30ae208c2073c131025a006434180e711311ac60c481fb017108d6358874281170e241c789b8807b022c01e82e7025a0bbc09781a904691a1e4dc83cf138900f65eb803c8c3b0e6421440d588ce117422c8463115e073c698403d81aa022c01e87b10e8a22ac4908c9b0d0e304430e8b6f19b5248647281ff12d522ae4a381ff119d1d1617782f9043a1d1404547b185de0be410e808b007a228444a81ff0e8b04c4099801308ce116401783c10e8a0f6403887428f2f0f4444a461d826204cc30e464387a2233a30ec02f002513161e888dc87bb1dc438e808d0e6905c617c82ef0f2d03560458131026600b4009408b807a05c430e8467026204b422c8133116622044e880170716011c1ee84c5039e254c38083c1073e26f43d8808b002600dc48680d506b3194403640d597be190c06a8358898b22cc44089d107ba011c1c5801700da194432d84c51a390f76023838b002e04c4099812f075a26f43808953039e01b432986a307a20f7467888e48c3b05c430e8881115604cc09880130072243408a8c8d126922ae01e8171110218744de81330262004c00a88b31156254c01b890d0342046c4d348ab8722347a44fc06d1892301a3eec5af0c4918760b8803d026204cc459888112d61f740228017075a0e4403686510c9e2f7c2ac835b093e18740c4894b11c921d6098812d006e039a3fcc6f512691f764de870103691e5e10f8cdc8ec3005c00e88aa8d07006c00b889e8cfb00dc5de465d8ab2187447245b390fa0e1443c4171800619f42828171070200f417c813105ce0bd423181330e6e133c38081f10ec2216c43581cf003e326c1c4868310fa1974276842919be217c21584c5075212d41b185450b6616623b0c39502e119f60b88131026619f43808737872a0e3c43c467d82e20e0401e839510b62224435856909b6073c25f8c9b07121a0c605887d0d461b9c11884f9040221b437b842b0bee224227fc5590d5d0df6276855282e300f439b81710af61f74490889f097e006c43a86550dda13ec26c84dd0f2e19f20b8c03d09fe05c42bc87f882e3119c22c8133026213fc38083c1000613441be80130ec214140b8494b83f633723b0c03d0e6e13fc2bd81330262004c01b87011296241408a8113125913fe01e873712fe1d8427f857b17b513fe01e8737026204cc2bd84ff12ae136c382894d002606d401c869f11f113fe01e857b0e6e25fc3b0837d183219445ef8b6f09fe25324bfc0470b922bd21bec03d0e6e000c2af897f06fa1fe43b087db15eb0f445eb88ce8ec3119c22e845908c634c42e48af5008a010402189d912ce23844988761053606ea682c9b90fb625323fcc46702621164099870107820e7c3fc89b907a22f5c46e47f9826204b409983ad0e0a1ec426f801302f200dc3fc80d712110df6001803d0e6e25fc1be8584994f022c0024c73896615124a5cc7312961b9a639cd111a1e136426e879714110df62af8bdb026204cc28284ed1832194432a8bdf0dda14041be84d10e0212d45b785f70bfa27342c689c886fb17dc5b7867d129a10ac1cb837c9833005c644806d008a010c089892319f223225edc1cf19361724341804100861a8c11881fb02263374464497f8abe1f74490889f097e006c43a86510caa2f7c60586ed02de25fc27d88ab09b613741cb88b90cfa10ac66f497f8abe14042f78259113e006c25f82e708b20d746888d0f07f2168c45c84d909ba22f4282867d01e2151a43ac06d008621d2490c7dd026204cc00980371132045443ac11311351f760988133115e1f7426f80470e0222ac00e85631a1d1f7644f88af0fb7011c60c47d980a61b5239bc85b0e6e21e401e857916de2f7c3738d0f09b2137426f889110fa1e5e215837e8e6f216c01e800305f204c417381330e0207c443581cf097e326c57a8c0b11121b9c28282c10e6e157c27d84dd09be13842fe8603112221f4436888d10ea0a2621582888e6f133c09881330a8215ec3ec8361002519f6460895b0b922bd40228041141225ec67c88f08b73011c1b8423586a2058a01ec98b19aa00f411a839510e108d6017838f1305044e098812f085a042a01ec98b19aa146c00a88a508ce04b422c803d005e00b40158983129223fc1e08b6f075a1b0c325816f01ae01c43d8403d9316335428d8235002a2294438811300da16e401e897e8a3712f425f89830076252201ec65118162f7c00a867d1336182428d8797130600f401b88ff0286265c2c682750b9500f600a812d12921cdc01e4797802a00ec01c894911fe05bc12c82610bd6265a28dcc0b17be00541fc835d130600ec4a4851b02dd19f632a86ed09ba17dc27e45b98ca2302c5ef85b916de260a2dcc03b0072252461e88fe822704c40978047008a010c4c3895d124e32342168113054a260c14d899b075a25fc26e8bda846b335400a898b000604bc25b84cf09a213344c18949132e16e4438803d072619f41fc835d0d86195c325825d12fe01b4022804304691cde14c816e8cfb04b409781bb04e203aa2dcc9971292260c173845905ea118c01588ff08320a1c1ff82610ea9146e209841111fe09844cb43af8b7218921afc4af0a8908d6493867d12b9)))) (q (q (ReplayFast.packedGroup 6 0x9c63be803d0122017c003806b000604b409781b90cbe315429982708cbf10fc4a5465b807a024402f806b000612d426881b48c93157c275864313a222bc4b3893113c2005c1ca8cd7191d190e2ab80170c860e2c4b589350b8627c2321c4d9071a1f6c036864f0caa3114376850109f6343c2f784bb0c86248c37189428c8713944ad89cd141a046420889b504ea2e922abc8b311362284460838d0b85150e2588d35000507364e888af12ce24c400b839500da193c32a85590dda323c28089e10bfa16344ee4091800a073404889d111c2261c45783951912193c2ac8d1512ce195437689870af614040d08603134502460e68005007a00fc1b9838d0a861e5c00b806d0c9e195462286ed07a2304401f80631192139447888d709be000c268850518b202445b645438a86005c3cb454380d600f403484df071a00fc097806d0c9e1564622837108360f4446986fb1979150625e835a86e70f4447242df83f615720e6c005007a00fc17c82ef0d0613fc036865118160b7c0e6818f04390b7e4e8898701aa30c44a741cd807a01ac0da8197007e001427f81cd05be0dcc3ed80e70b9215a445c42df800614142ab855f0fb6190a0e6c03d00d606d40cb8063007e1a0c001800509fe01b43278c450ca2302c4c589531166239449a82df039a0f5c27289bd099227a44f8872b13d913fe1c5839513a10dce46783d712ad039e4c388d707ae264a002c03d00d6019c00281b480ef25ac4b98d1112c50016035803d00ce06e4177806105f208740328541000a0e5449a8875022a2432002c06100ca019c01f8077116624d4472896b1242001203bc007007e019c0328061025e01dc67787290e860dcc3a380e701ee2322073c0e707a6193c27f897280ef000c28284d109da12d4030806500ce00fc2bd807711a6232444a84e1002e01b432786550ab21bb464784fb11e2024625d858d11dd01de033803f000e039c328864f17be196c2ac8d151142005c03b8b6f12c6000c2688007025a04bc4bf809107520e5c60940e780da32240734541807a018403380650006257446b898b114a249c2708017072a2d9464489930ca2193c32a850509da2f7c2ac86ed16de323c4c1899b19262d9c4cb425d8c9233d207dc2e708b2150c2a084cd0c4903be2758556816700ac0744005802e322403b80050c9d02b60138bf10d86192c0b64003816623a412e865f000622dc01a80ad00b63352056c88501f6197c00188b7006a03bc358896f110a02cc4748041015a255400d8857024a01b410289e481df275405980ee8d6304c4099806700251a06014809e8cbf116423383bf138202cc47480ad12aa000c45b820d18c6072c014888507220104308c4cb004e1a040b640b3816618444c7812f0cbe084405c465f93aa0f3c4fa40b3800622dc308898f041a04cc0978061046e02ca308c0ad000622dc17c82e7045207cc106c467025a116409980a3013a00d41df40ad800622dc233813108b204cc019820d0c22275405680ef87a223a2056c055110a02b432f896f0c222754274803f01de000c45b812f0ea2193c2ac86b08ea300fc0368019195e2442308c0ef0cbe25bc00188b70066119c096845902660184474861113820efc05281e3131e02fc4f2461180ca018402d8885007e23a449c80ef0cbe25bc00188b70066279408c89ab0356263c0ff86af0af61a3c34986a30caa08c403681cb00323204139891081df03bc07d888481df184402d80ef13a91c160198cd48cbf184402c8063110a197c49c40ad800622dc233803308b202b232fc1a110b5184600188b7026600cc22c84670262083638080ad877e318a001c089015a23a41068611000625ba106c20d0cbe2214233845901120f141c0839118262702308c9e50cbe221400b804500da193c62285590ca22f7c10680ad11d204c409984e116de062c4e0870100c201744ea8ca91271083632f8885002e02b442b812512aa27941ca84bf041a25bc0228b7900da1724308420d815a23a40448003826604bc02f8003041a02ca32fc0ad193623a220bc38f0e0902b60988133015a22141e983d113ea2754276805b06f601c400940ef87122792056c089015a03bc01e806704bb0f444ea40ef8cbe26ac0568017026204b407d819f191225544f28651097e2f7c605816f0ea2097461e8259138227e44888039082e03ba32fc1a5015b03ec6448c4900ee01044b780ad1272005c644864f000a07fc4c7865f0b9e279232fc017051e26ac4f281ab12aa15dc67240ad92de010407d8c890c9e197c2ac818b051602b232fc4e113c903ee1ca89e4815b04c409783d113aa019408440058cbe15640c280ad01f60012672c39509c22f0266ec06119b9336e1c58d16995712e427d4c9b80aa2f5a646c3cf130d306660883d307a2276235ac6990d691ce639c87249823119c22e845908c623ac1e788e097b704c40968caa977b04b4097816295eb182c312494b825a04bc0b246a199361a84118485b823226aa3d8c20119e6301a3a2c03d0f62217c42d874503f622aa3a2c85f00be21c444081b910be017c436803f00c221f427481890d1e1a8c3a288850d1a302c64d886b09a2001c096812f129625fe0e5827184e205fa4a5c85f00be21b401f806110fa13a40c4868f0d4615e411848ab825e02e23d8c03d07a221f4438806710da) (q (ReplayFast.packedGroup 6 0x1405e89bd02261ac4019895309960074096806d0c2219440e58bdf06b60ea40514113800604b409989d10226254c0f780330139044e02380bd137a039c018890d0996011c00e8003025e01b408d86510c9e269c5ef8c0b188a0d740a1816f07f227b412c84cd0c16172c2c689f109ca1fe2073c0bd137a132c00e812d026601b4308865103962f7c0ee80a4817b000c048c035077a318a03bc091000a02f40738007006a00c4019807702d615ec1028cf9049212f40898d111a1e14044ab891509ba17bc08d8a09135e0a7463381fb04e21af436186a30c9608cc602816e84e334440a182891409044e00386e70dda2f7c605865506ba01b40218271022623d2138c1250d3d0926097894d120a12fc4e284db09f61b9c6058c3d022a267c37a892c840b15ec01a80330062000c124894d120a237425f804100da194432a8c0b0dda05bc27d826109ba136c4e489cd040a2712124c57b000e00cc0188249025e1b0c5ef86570dce01b468780410086137446488f1054a321a124c57b0492194403680410086044c4644249897a0d7460582490dda19540368041119e04944624249981612f41ae83f90006343c28084dd0bde092447c891d02de09642d18919099a17aa124cd0f09ba344460584bd06ba000c0a1812512ae256c4ac82058a0a16342668c5882d7001405e80e7000e00d401980311292260c28d88ff01f6235c020806d0ca22f7c605835d024b036c0b740fb825e318203bc0e7000e02f4048807700da01140218113124501de00280e7006600c401a80bd0122022432a86ed01f601dc022812480ef1954376865117be000c4ae896300ee23ec2bd850509da050c687897709ba13344bd858d0969049625f8651181605bc61883090caa1bb43278559024a14246728d2510aa159c0de8205049103ee4a68949128e12f42bd84e109f5039e05e8091000a000c09881330d62039c1d483bd01f605ac03686510c9e2f7c2ac82711882258c357801300c213fa0b5c131026600fc00940fb81221ac4035816a81cf318c00240bd812200140358003002a007400d80190d6202f41cb83ba817b253448284d103de05fc13981b881230014001812d0266024428280e7017a005400e801b003215ec07d83bd053503ee0968133014a07bc4a688f9099e104c1b540bd81f60d64328806d007e02f21acc57b0006119c096845d08b2118c0998bdf1816150c1ac8c41075202940e581ef186232c469845438006119c096845d08b2118c09984cf077a0dac0528411039607bc6188d3112b2011c26f84bb00da340c5b64359800604b4099829b9a0a07360f7809c81f7001c01a8033053603ec1d481cd17be15044dc894d0af61f6a14dc033006a001c233845d08b2118c0e581cd181630c46988cb1129907361ac80bd826604bc0238045008202f207dc12d0145039e001812d0266261c02384df01ce01b4328865517be302c37681cd04e2029428d84fb0abe03ea138c3a9077a31044c141cd8006072c0f78c311291039e096813304e102460028131025a04bc04880e70aae150c4ec84db0ad2073468884bd0dce1bb45ef865506ba01b41fc803f008624c4084829b1346046c65a8908839b000c0988133137200d400981cd007e2f022a1c003025a04cc023806d0ca2195460586ed079e181c2e489c50a860ef461881cb0149172626f85c88c0f137c01a89c50b9312f45b64557800604c40998015003a006c2a181cd07ae13fc02f8012839b119c096845d08b2118c0998d31039a26e22a1c12d026627140e6895689ff04b409988dd039a233a073c09109fe039a138c01504e113fe02f8bd681230be4177821f0122261c4c983d71156235a138c01d0036260c4a481cd877a07bc05240c1800e2f5a048c27105f20bbc10f800501222764233845d08b2118c09783d1017223aa048c045000604b40998569180e1b543d88693097a072c32a806d002a02941de8686800b00f4002809100be03040e6827192ce0f3c4b941cd807a024402f80c1000a13fc0e6805d04e21d8400b8019114a22bc44d8557117222643ec81190976229c30388bc84e300f401f806d0c9e1564692827104023232138c03d007e1384036864f0ab2062c1458c4500ba276449e85c306e20464504841b135e18242f341cd807a00fc4c588b312d627a400b889e818307340018505007a024402e805f000a336c060827113a225ac49a85c301de27c2138c09119b600f401f800704e21a4c32a806d0ec2005c00c8bdb113109c60028091039a336c06080030a0a00f402e805f18fa03bc13889671262323c4f04271807a024402e805f007e155c321801700da193c622857b124e13944cd40c1807a017402f803f03f603044e8896704e23492060c03d007e0304459896b002e13a457740c1807a00fc035812d04e234944ae88a1124617242bd8017128e1c8c03681b90c9e194c43a86a311f608c40608ca684e300f401f812d025e1a3c34986a30caa01b400b88a502c615ec19f8232839b000c282803d0122017402f8005007e157c324865b039a150c0fd838b007a00fc002809100be01742af81cd095a09c445988a10aae137c692858d0ab222f437284bb09f509c62af803d0122017c002803f00d6119c0968459002e01b432786530ab21a8c0da827107820e7c3b8871d011a08c44c58d2512b9) (ReplayFast.packedGroup 6 0x50624286270c4a148c29a814090cf0cc4431c2c906a1192e0ca82ac86132b9432583088b7f07341798288842716fc338408184260202353c02d044919a60c68d47168a053c0e644778cd21a9a0a5c2a10439049e185847301ba049a09ec477061e052c09e407780ee0a1a42fcc6100c201541cf485b800e03a242bc00d000e028242ac33317b91fe6447861b110d1f660e280951a9d14fe266853e8f2f134429f477f832208823b0c4af0a7d0416082810100251d463a88abf0c022b3a3a8c5f50be62aea286c31d15090206040850c8e8f19ec2dfc667023d038e2df80e28e8b09fc26a828282a7054c69145b3849616ca105c1bd04151cde1228586866b0d4419a816483b3192c0ec472b806a31ea202c47301b21012394c6710a97199c08e420b8a96082a33ac4f30bc9052e33a814a8e4713342bf465d812607a432e80128e2713cc306470787d608c624882308d8b06fc11b81f282471b1409146f788e61bda37dc473060a1bde06c81268deb015402c821c8dc303645b146b58d6a19ea35dc24b054d1ad6333812082971c4c0a546b1829e021a357c057021d1aa61c084fc8d3f0164383468f80560a12343c19505511a1604b81f08d071a142d5424d849a0a0233bc2f3050d192618e865e8b7b16f432442ed8d6a0bb232fc52f0c4d11660c682a8838718640e182fe8137026c22c46438162190a32ec1b300b206ea32dc2ed0c971a64339464982f60a12070c5c50505037e06f80e10025038e18d80e28c8702bc009425d84ba050a233c24d0025082e0a6832f041511662438144841b1164233820d0789184e0b981b48c2319dc1a34607806a0daa2f5c011021d176e2c984b484cb099417f45c9863e026c0fb45b386720bfa2c5c17b037515a62ed85df0969155e12586a88a87090c2c345278afe146e2a78551096914262708caa89ff137c5b6424f89a6093a11ac23b0469024625d809081171324045414989220522272c30b0dc1136e02e8cec84130114104429781960a5a095c04b1971030e09580c2898b184c2c54471861a0c220b5c31d02d504f6187813c84f3014c13c4143804a050a072c42f01c9118e01c8b6a88bb014427240e789a2039a05fc4d3017d114e18b8b3e877312245bf437380ce1bda1acc03b19010c2623a8c3685eb11d43598c3685df304c1dd81f08327064c02a81b4853711c406c830f024d0a260c68c7884e3176c2ef8c26849f0d8c2438b92849312d430b824f0efd08d60c8855117a508c661c8128840b124407b8128839b0cdc35d4171874211bc229416b8b76188a09ec4770279044e02f8c6681f714ec31340ef8932059a073c03303de05fa06ac3b3077211a2060c0451a4902fe01c88cc817b015c60b40ad8856179a048c4dd0be613f2045c26102dd01de0d5828280630a3c0fc4005800a022c02d839b015900160458005000604b43a2887101220e041cb888110f215ec25e80bd0d620054018803310c621ac089888d099a01dc3738d1109f6222426e850518b21634448407797be302c6208077004d02f61cb8879110221c42bd838110da138405f8d0f10be1b940308559017a13b466e837f03f610b40c4804f10cd02f6030817081230244002874500060eec39b888081230014440800500061d141dd887910e2022c2bd8091097a001c06a86e71a2213ec44484dd19be10ac4484091800a1d1400186b10179022e04580050122039c0018745077616cc43c84bd10fa137c4388b6d0dce030406acc0b17be12f400a803100660d74431812510d503060028745000603041e8885f00be02f605e81b481830f4407d885e8117024405680c101ce024400182f905ce0bbc17a812f00b2015410e80ef02d6259c4708d1503fe15ec34782350d46022c11884cf192231341dd81cb01aa104c0bf81af050505ae07382ef00b20be402a821d08ba119c02b800308b2118c0b588d311920e241e785c311d623c4282816d89d615720b5c09101ce0bbc02c82f900aa08740978389046903be02a898707a2235a073c9d1000a220404880ef015b338401e4091826204cc0738091073a030405689d1002603be02a83728183001c014803c815b02b4001812d026607340b540ad82d60e0400182f9025a117417784630266027404f81cb0752149c66a805900aa015c060821d01de10d402484bf015a13144dc4091800a000c3a28091073d044e0a1826115e5039e00281130e8a000c1cf803501cd044e089816b80de00f2089c0030052039a060c2f905de087c0604027804e132c0b640e7825a04cc04e8533013d030609780b9183102f609681330399029606d80d90e3101de1d481cb014500160358003000a01dc1c083bb0e6e01dc002800307020eec1c889bc80ef001403b898b017a26f400e811312d602944e880e709d2011403680c10cba193a073c077022625ac0228005017a26f400e806b0006039c03689530ca213440f7817f17be06e41398275121a050c4f640a580ee044c4b58045000a262c05e89bd003a000c096813302d6001c03080e711ca01b44a986510c9e07bc5ef8559014a32e41d48b3c82d701dc0028131026605ac4a981dd8066004a0b5c005022601dc4b58045017a26f400e806d0ca2302c5ef84cb01ce0d740b7803101b62432089c077000a04bc08986b10062243408d816b134e010c3fc416b80ee))) (q (ReplayFast.packedGroup 6 0xa2c36b495585f6185c17881fb043e061c2758203851610bc2f64001834606bc0c18001035a138c35c82c10dce2f7c17d82f10406087c275878512ca1504275878512ca25a402688d500ae186430b814f18c2154c451851b076213444b8420392d2013460488d48307068c0d681af09c61ae42ac818304061cfc4b4804d11a91cfe68a805311c5080e17b82f10405060e0c1861d85ee0bc40d181af04070aa434441838c3a068c0d681af09c61ae416086e90d46156417d82f1043a060c1018d1511e60a4446d420392c215ec15b82328307060c101461d85ee0bc40d181af055200040d684e30d72156430c82fb0c3a087439f82031a2a08044ab88ec8407186446a820312ae25d230ec2f705e2068c0d782a9035a138c35c82c10dce2f7c2ac861905f6185c4aa81870dae087c276861d096a2594268847912e1255e276855c92ab07ec17b82f1034606bc15486d68d7315644af898103fa24a435c899d052232f44c4890187362ce235cc559130207f449485591a6e10bc4c48279197a07ec1458ca1132a0f5c44088d889c706bc0d681a30c2a1ae437284e3131a257c4c084e1162e266426a8955133a3244302898517d212f41fc835d082a0094480495589c22c5c4cc85fb09fa12f464889848fcb159c4c484ed1329138e37281af03460bc417b82c1135225b427189d300a61f942e885c318be0aa449b86930d8e248c20d810d029e0f4447349538c32185c3c284b5137e13540a189ee8fcb068c0d786e50582138c4e989f3129e13ac3c287e51179253e1e789ea917b186430b84b4910b30b410e47e5834606bc37282c1137e25b435c84e313a613a402987e503121a4c3638923083627cc016861705e20bdc25484d502f6178c2f689ef054e050c02b890f018a221407647e593e6068c4b6861903f608040b689ea8f0b186430b84d70969138e2718d3713e5138e0d181ad035e25b44d486190c2e0bc417b85d109ce0a4415484e3096a12dc26884d513ce27bc2fa85890f0a27ac16f896d0522139c02d81870d221ab45ff85d68f0b080428188bc89c725b414882fb05e213b410f89eb04020e6c3f242c18c32119430b82fd08b6115c271878509ae22bc25a84d912a62c5c16085fb1922283a3c2c6190f0a25844d084e11a22343c4d8855f06f91e1630c84650c2e0bf422d84570f0a22bc25a84d909da253c4e389cf0bf630ca4a7c4bd1a2213f42fd8a0a929b27dc68889c28f0b134426a855509c225c44bc85710f0915566808b1713f5138e30c84e3129a1ddc2aa81fb12aa255c4b2894f1a1e13ac6a1495792ae32b44dd49578c2e014c13c86930d8e248c20d8cad0af2140436f85ef0e2a273a4aac777195a26822aac7770aaa26844aa8d0e8eef137c27089688aab18644ab84eb0eee15524abc957195a273a4abc5fb0a0225562af80ba929f25a44b2897d0bf624f24a6c6190c2e135c25a84d909d625344b0897d0bf60b024a6c94d00a6253c4a9c9b7192202444d9494f962e3244507857b0dbd25364d28b17129d138e4a689a512d2276c2718d11162e26ec4a7cc9113bd253626f83cf13622c5c503894b1922271a4a5c603127925262ac8d1512ea0f5c4b4494793a626fc1c38882928712f425d89ca927b12f41c28c82927313bc0da493589c213f212ec25f04b9052e179814a9263036410986f6841702ac105492d863a11f4542492781ea30ec15a874689870074261835c924713a462e485b801e216a311c3170c45234623f814491930c5c32f430f860a0c3a444c3211191022e011808a86170c2c5f742f984aa22220fbc2f9000a144417381f69103017446846e380a61b8a17ac30d05e91a76032869c8fd304c44404325864e0c943f442818502303c13f492189e233aa48ec2e105550c3e186830e92331044141491586520812488c06318ed243619e82fe92130034003809c920b13d425a4287877a0a1a47fc2eb05c20a0247dc0110016028247cc0c901d11f5e2448628861f0c3c3eb45b3825e16ca47ac4d10a8923c660983630c8a134c14248ef899a32642a248e986620ccc5f648e5895a31ca233c5290a5e0daa206c31b08ce037c141435f89520d7a204c40d0811181e2678362850f133c303426f85d60b84143426584de0992470c46705fd237625884a90b8903863a280e08bd70ae43ae4517801a17aa184c08d0a2e0c2246bc0f70e8e081235ac0f70d69218e18a886291a706540dc40f1891203c22e3c4d50b8d233e268817e8b7b0b4c2de468582ea1a12466c02918c902d600480070169176e2ed8468919314dc2db862281370c7c04d48c580c62fd2460c31705970cc416543af862e0eba23bc25108ed22f667f8186917300d463548b787e211a2459c5d90bba1482457c4f1189522ae0168c42890312a424048a78a661722452c4b1193d11de166828884c711dc13148a180122b9a44fcbcf19891f7619087dc91370c8417f489982ee07d244ac4d30b9514f60f8850509a214f20edc4d303b5224604183a6816f004400780b6911b08dc0c6833717a522261fa8598910b110c03948818c2e095417f487d8022002c04f40fb864203ea240c4ab0ab90b2e1658350875f12041d7487984820c4c433487584a20aaa438c52f0c4114d624285348d4f06cc35381b890db0ccc11e886b85aa0d42313c3170c4914d629a85b70c41) (q (ReplayFast.packedGroup 6 0x1e1427589b108b6115c30c846505fa135c45783cf134917e61c9838d13422694278878481430004018887712c224ac4d482e905ee323c2ac86e5014217e41c08393071a26844d282df06b2246457545f9812226cc33e811512050df630b8615097a0e4c27e80910bde171c4d940a183fe00c44d489611256323c2ac86e50d1a2f7c270800110ee090c0f281e3135a22a414989a101420e041c68aeb134a10441be89b3136217cc2b240a1897225844958c8f0ab21b942e884e1014213ec1be859d8ac226c2149c01709723462018c1ff00620a4c34881ff00620a4c2fc859d0d7210842fd84dd052633242ac86e50aca1a6a35cc5fb0526157c35c83950a011ae63728559199216722fcc03103fe0a4c2ce85f9008a0e5436f469b823224ea2fcc5fb09ba157c21085f912e224944ba84b90d7213f43728c4508ba1a6a35cc38d0d370df44b445f98abe10842fd84dd008a317c2ac86e5023224fc49d8ca3071a0df449944218c3218542fc437d8c320df2149c001110621bc43485fb05261a6c30e888b09da21fc21085c28d37323c2ac86e5009e17ec27080010dbe13e41c084bd097621ec447841115d5187630c86150abe158444385f983ca1e5a149cc8f0ab21b9427080010c32185c3c2887b097a13e42af84b509a2221c2b08553111500c617b82f1054e000430b82930062224c160c4f10bf100c62ce803109e20b02018c0450c32185c3c284b5096e135430e86910bf22514507860100611a4608c89368c3b185c30e85f913e5187630b8393139e17e621585ec85270bdc17882a700020a4c3c285f9128e18741c6839313751876000842110fd17e634d86170bf21874441886f112621ec14785e5097a17bc0fc461d823217e630b8937128a24cc49787770bda179420d85ef06e2327449e429380020a4c437859d82322492149c001052613ac44982c182322512149c0010d360bdc17882a709ee0a4c1478933079e24fa149c4d90002062c34986c70526106c160800106e20e04210838d126e251c08b857995d6104c4874421870200044418869070a045c43d886508262baa149c2930841159625c856109f1108600082c19266046443f42938bce17bc26c818b0ab21b9400084210582157c149811909c70e2444142938002140414944218bde21a449b893f071a30ba160c2c10232222a160c81b0aca0a4e08c888283ff00040dc40bd852217e440f40a192c224ac4d285c3136d00060d181ad035e000405080bd03fe0e0469b829315d6104c1c489a509c624ca149c77705ee0bc41538293070a24bc4b289a1130a07f414785590dca0b04210860512861dea210c98512ca0bec30b82f1179a087c4e382010fcd0b0630b86150bde18042f289cb0952171408b8415120d0a4e3bb82f705e20a9c30b8615134a26244b48933137607f425e85590dca045c485857909f217bc30085e513be12a420a85c483ff02f40508001070206bc0d182c103fe116c2308435005a0ba417b84d715d60d9c64883f908260a0c0bf809b052626dc4a28117123d0a4e17482f705060bc4153829312c224ac4d28903052a10743f880d70f510a4e3bb8421124a25a447e89790526107412f87f0884317ec1488421128223dc49984bb04be16243818cbc884317ec0fe86910d5a108420e84e3822e242a210c2910c2a045c40b87f10bae167448d42df89ae118a0ffc389071e26ea050c001014206b44c681af13520d140d1896d035e26a449b828f05e20bec0d6802d00020e0417b82a71a4e08744c688e703fe0ba41a887e28583000402d838115b5061630c8956817b0004050c3811155000600080a1030a274a050c00109c615640d789a9034625b40d6898d014224dc622805309d209e465e8923180e04ac0fd828b017a106c65089ea830b00042718559035e26a40d1896d035a263405089370c2e0b0447381ff009604ac0c28c5f09b20a2c45189f28583068c0d681af000226342718559135225b40508937186a1872050c619009e10841478c0709b2061416f89ea8003138c6228559035e06b40d182f105ee1ae400082a70142345427082c11256232c4428945052232f40c3893304020e6c214893e910b34dc499805304f2248c60381fb0836328449f42c189c218640278421191e062460389b1136e07ec0b640a183460bdc17881af00020a9c2718c450c2e2494050877712d2014422e837112fa106c2f684eb03070f3c4ba40a1805a016c1cd80728003068c0d681af09c61ae416086e717be000426c84e103061dda000c1a3035a06bc27186b90ab2185c00080a11a2a06240c581fb051602f444288eb89e2228e21985ec910b31142ac8c0703160a2c0c481fb1a2a119430b845b08ae118444285ed09d61b5c475488588360dc436b88e2817b0a2c0d780bd0e7f1b5c46d40bd89c6156462f86d711e5028600081a3035a06bc27186b9188a0bc417b890112d20dc420d80bd0e7e0aa4050473f8c320bec17884eb110a157205ec949185a2352050c1a3017a23f40d781ad09c61ae416086e717be00b428b88ab073a25940128b6f08f215044518971075207bc05046ab885a1aaa0c1c2f705e2068c0d78d370552186430b8785096a259426a8979028623f421680bc8003060c69b8183034606b40d784e30d72156430c800100a61cfc4aa8959040205b44ed4959830e) (ReplayFast.packedGroup 6 0xbc430a82f7055227cc2738291199217d42c48695103a1f5428a84a680ef0084074878512da00044e9894700ee01d630b85e30bca106c145807481d30084018807709e213ac4e989eb085e0f5c473814f018730a426d40bd800201b41c08947023615e203bc02112da028417882f7055202f44f94075983a248a025c0210002220a010c0a10062000417882f7037201dc074886f10f6138425e802110fe01d40258861186a0aa444985fb0522030c49a84f907021874214888a818713843728559030e07ec216826a80eb0004010887f09c2185c03a86e50ab2317c0c58893051623aa03ac001004221fc03284bd09c210b403a88930bf61b6427c83810c3a337c44540758c2e13c467d85e3070217bc27e40218002252c25e838500a61b6444984e110a203cc30786e70dca1bb45ef8559188a06240c5837103f60a2c146841b091e328444583d707aa153443086c100ba332c3c583ed10ba01d4010864706ba0d6c23781710cb2030c0a184c481d301dc00081b9014200c40ff80e9008e0e340c1801d0ac624f20c1c38d008e137c4b28183139e08440fc850084230e3402384df0dca1564622818903160dc40fd828b083632844e383d704d6237a0c1ccc918a60842074c1ff00ee00040dc80a1006203a44b28045030633242ac86e5072a084627086df03f3328c2af84211385060e4dd8617139e060c21984f119f612dc2f68381051607e2074c1ff014200c425e839304220b040748bdf0dce13f449a8777186a25f2074c031014207fc10882c1072603a41c3829312f2050c47e4293872612f430b804503f20a2c08d88eb121503a625e801d07260d6c1d48cc707f200c405081ff04220b0430c8615006e03141be804503f20a2c07680e902f605cc2a2845513ae04fc14988b086fb031401b861908ca0bf422d845712d225f4457817b01d90b061c984bd05e20bdc2e884dd055213f437386e517be1564664896912f201940a188fd085a305a108c393097a185c30a84d50422137427e86e70dca2f7c2ac8cc719920fe41be421189aa0e4c25e861908ca185c17e845b08ae185410884b5115e136427e86e717be331c1c383f904fa1732108c393097a185c30a896913c624d43738bdf198e0fe42b041ff8c0602820c1c61908ca0bf422d8457139e22bc4dd4077858201dc1c684d7000206e405080310c2e18540ff8183042225e4208837d8b9a09f41be42118f0a13ac4be85fb09b2135c01d846508ae12ec58b85890dce1bf42b2836b07a22354108805d199602ec2be83c48acb0fe420985ab04be23f21bec11b11f907fe03b82c10f0a135c05080310c2e18540ff84eb085e0df420885618c0a17121bec78509b215841be838d07ae159458b86e51102046c46345658236246a2b0c78509b203141c685610dca2c5c1e78a068ac3156465e83d105160f3c087805d11d907fe1608077071a011c1b6878509b200040dc80a1006213dc0ff8503141e2c5c3728c4506e2106c1e8888111e5140e26b86170c2a10442e6827d070f046c48f41ff871a011c36c86df097212ec2af8421017627ec11b867d03fd01de16084d7000206e405086170c2a21bc029807708222bac2e283810c0a224c2bb86de80ef014c3c2800105d20bdc44784bb0c020e1c57583f90826219403b825f06b2090c0f288870a06224c62f85890e05140e30a84eb1116187430d8806870f014c1c086d911260f3c275888a830315646228cbd031206041b842c189ae0004050861908ca0bf422d82f108ae0bdc160886f10fe22bc15488930bf60a4422d84d708ae186423282fd115e207c3068411072e2baa160c785000206e4050861505820e1c281896913ae01140f2835f077a22c41ca8603002e158c2804503870e028400081b905d20bdc16f839715d6104403b835903ca07fa1c3c031070e01942b643878972028400081b905821e1426c803112d201141c389e30ac21b9c37286f10ab2062c145878509d6276c281842f0bce18144ef861b0a320ea4609844318a915863c284d909720e1c4f184eb13b614242b283810c022bac20889de870f17ec3778cc885831e142af8421058225a44eb8045097215844ed84eb13c61b641c08aeb0826046c48542c18f0a13b416082df06fb046c48b42c18ac20b7c0ffc11b12250286018800105e20bdc43b8961008a07fc4d0878506fa269405084ed055206e44d489b10b3a1e1427689b11352136402282c1070d15b6216839706f10e1e4d48395070d0df64d481ff13421e1426c800110ee25840228031071a06e41be83870dca1bb42ac865503120f440fd88db00ba332c63a88a8870f1e1426c861509f6140425d85ef1366104446e41ff92c200040ff89a5037226a425e800110ee0e1c274801d008a25441bec55f084215b44d641ff93522584018800110ee011405089b709ce0bdc17882a9072606e40ff84ed13620df4687859d8abe158421089ac86fb0114160c6e50ab2062410481fb0e7d07fe273800110ee007430c8617096a13440bd89ad06fa1b9c5ef847881431864232861705fa116c22b8cfb086613c445783810bda178c25b828b0bde07e44d440318002185c17882f7054e07fc018887712c226a449584e1014226dc2fc86911342167434582c11349167625e86171a1e13f42af85ef08422f342ce89ac8d171384022868a8d23))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec45f80e713f5079625e8393198d062603b85590dca1a4c32a803109c200840d580bb03121e140f28045097212ec4ef89fb072a31d41cb83bb117d07961ca84fb0af61f920c4c021017601dc2ac86e50d26195401881ab12860e5427084fb03ca15ec4c240c183de151203bc031072a01da05dc6170c2a09d430585c680ef00c401081ab0c2e185403b8189017609d42e385ef0142030436d40a1803a028205dc021035600c403b81890176079c060c045004206ac018807703121bb432a8c750dca301c68a80c103f6271c46f88ad00f607e4647892f00ba06143c589ba83f3271c30c816d139d079e01081ab006201dc0c480bb0dda19540f2c01d048d02ee4a18045180e13840c5828b018207ec27d84fd0abe17bc05d809103ce0074060822f048e19445ef81e5198d079e30b89cf179a271a05dc0bb140d079630a85a30b3e20cc167880c83131384022818b0516261400e84bd014226640c484fd012217bc4ce80ad1a1a26220c4c01d0ac5028625e86170c2a09d426a85cd0b8e0fe42f7835d17b224d203bc031004206ac30c84650c2e0bf422d84570c2a135c3c280a100ee062427688af132a2674048899904ea171c2f78c2e831301dc4c48d0d1332060626b86170c2a09d420885cc80ef1e14270804503160a2c3728181132a13b42758989133a323c494807707a223620c0c20911b21b9462284d709c201140c5828b018207ec30c846505fa116c22b86d71252323c07c899d0b7222bc4c440a1808a00c42708021180e02842bd818104ea09cc5038917097600640c1c4fb1a06091a0c0c045180e345447684d709c2062c145861908ca0bf422d84570306282c45789db031231d445d80e713ee14243728c45124603e449f805d030106263278655188a1bb44918501083617bc2f34183808a301c68a88ed0f0a185c30a85d1191e13dc49f8061030222ec63a86550dda02442808a070bde171a0c0c04501ce01ec4fb87010a12031437689170caa006403640a1806234543c280c103f61384022818b0042185c30a84eb0142060463a81830312012c04881e303ce039c0f288be83cf185c30a89fb03cb15ec34b85c683c7135c30c861504ea05cc4fd88bf077a15120c4c03100421384022818b1a2a1e1427580a1018207ec0c08183191e31d414586e5188a248c20d85d3017606241698173059e1f7c1158830831300840d581e304d6062444b41e3913a062607385868307011463a828b11e6230c2bd806d0032247c13980e7011e14243728c451246106c07c81e31289060627086170c2a193c32a8c450dda248c05d855f0a0213ec2f785d3097605c450740a18f0a13ac2768d150c2e185447189e3191e15ec49980a10caa1bb4048850113be17bc0b8c2750b8d028602e804518ea01b4458801900f60abc485404b8ae21422018c04b00420004441896d008a06ac4c6803113d6301c2b586930f6219540e5806d003a00644df890f04e60d62018c0210356012c018896d0c32185c050817109da12d42a984d10b0d05c600089d303021e1403a817113e506064e984e90002220c02284eb13e6170c49b81710076060c12381810c9d060e02e8017003222d4634890e82e3274c44189bf073e0074371883a8143186417d82f1043a239c2ae83d109da274a025c0011106012c1c889be80970e04000888300961aac1c589d2809724dc1c08aeb0002220c2098115121d00c6010896d000200c449b85ef11060114304860b13e627bc14a84e70b12339c0c5403180420b34169896d0002220c0d5898d006226fc00e804b0722091c0008883008a186430b86510c9e2f7c2ac8c0713d613b425a8953096e05f448780e9198d012e44189bf003a25b44c689d3128e13a434488e702561a4c32a824680630d64304896d0062274c3c2804509ee012c45a838b18ea0f4432788e700ef3114491841b192d012e01889d30f0a136401d81ef008a0e2c1e888e700ba01ec00980c5121e0064036864f0ab2161c645818880631e1427689eb039601144c6856b0f61008600082f105ee00c40508021009606e44b6807702e20aa40c189d303ce031422a4183814200844b6804b006200040dc807702e227cc66486930caa01141b68183137e007405e41838042012c01880a1000206e44b6807702e20db43c284f703ca060c11b80ba83cb090c0c1c60d0cfa079a0b8c183137e1e1427589eb08b605c422b861908ca0bf445789d30bba15a40f281e78236243a0f2c3d711ce078e02e80c5040d060e302800106a6078c00e81710c32119422b86150306279c0f284210afa151411f89eb07822d945bd88e683c70e0467d8946830727bc263817105d20bdc0c181e304b20a0c06281f9116a07fc0f384c283ff17bc35f86ff196e0fe426041f9803a0ec41ad86c30cae3224473842f09b5078e28889ef06a6119422b846102fe00dc019890f083222d41e3825f07fe0ec43fe4183803a078c11b88b507620d6c36186571912239c21786ca82e3011400086170952134426a817d09ae05ec4f389ef137e060c4e9894709d205c4101818a830726fc4f785ef008a185c67d8433070217b414581710316128c12e890f018a110c07641718d1a2f7c0a184c3121e03a61fc8c7080ef012c01080a10062186430b80e900ee12d425b84d109aa05dc4f389ef02e210cc2f1417192da) (q (ReplayFast.packedGroup 6 0x1444d08119125d010e4df8937003a0eac0218cfc80cf019c684404d808a14440188047007e00640d0819f134a274c4c485550dce2f7c08c89330236242c02689bb00a3007423c404d88ca115c2098c55196e0f12022c047007e00640d082fb08ca011401d84d70f0a012c0ca8197134a0464499811b1216104c05380c517e632dc61086b1081901160228031008e00640d0819f009a13440be817b135a270c4c889fb0aaa1b9c5ef81e5028604641fc891318e224ea026c0450062011c01f80190342067c30c8615009626944c489df137615ec58b801d082e1b9c4588bdf18820ea406089d68097186430b8904808b00fc00c86190c2e274c4f384f5009500c6023803f003206840cf80010c32185c26c87850062011402589e6808b00640cf81a1007e011c26c8785000200c430c861709ba0114025c4d1096901164d6808f023201d449d4031806215d42b7898c8063136430c8617008a00c42c584b4808b26844df89bb09ba273c08c892f08660112018c46508ae14441df84d9093e128400e83ab06b61af45ef86f30dce146402584dd0a0217bc02689df141e10ac018404d8b421ffa025c9a913a6019c08c8c1f126d011e01f80190342067c000861908ca185c22b888310ee21cc43f84f50f0a12d443d84b709a213540bb817b110e223c2b886010a021b9c3788bdf0dfa0efc1d58357008e1fe428c404785d20bc430a84a5008e16a441f886b0576208a023c5a50a2a1f4a01fc0470032000401f888309be067c439804b10f612f436486170c3201440008019007e220c023806d10d2013425a8191032a13bc44583d704d62182026c4df0c32185c20d8371009a218425a81950d1101d6217804480db01440238019000200fc30c861708ba224c27984b480a30064000803f1106012c43d84bd008e137c0cf8873034221dc30b82e905e2185425484d109aa05f40bd8887111e15542b886010dce2f7c0a1886500a20dc420d806d10d2117444985ed06a206341a287f901ce1604415406d97be050c43286fd008a031444980ed0b120fe42d383570a261b02028c4df00a23004074886880970064000803f0c32185c26b8c59079e222a023c00109c600fe00c803f0c32185c02384d718b2253a023c019033e00fc4c681a11352011c1b689bf003a01b432986a30096253a036c019034202f44d4404b8c3213bc2ae855303f6157c65d403f8032067c30c861709be0e3401f84d70f0a3164279804b00da2c5c03a85fb0a06283a03ac5010af6159c4ca406d8096006401f8785032a064430c861709ae31641c684df0dca31142dc841b079e0f4408c88ed04d624fa025c019007e186430b84d718b206841e789b0807f0e3426f8047003206840cf803f1302330c4d0403f807e0e3426f80190c1e012c00e806d10b2046c08c894100ea17bc2fd8a0f085e00c2036c01900da09f400e838d09be183c08d811910a623dc072891f0bf601d649e86e70dca2f7c62281e50a8216e423783eb08060e842478ad480db135430b86150b8e17342f783f9127a2f640f2404b807e272c08d8119120e24bc20a8bf8808b185c27982a50bd900fe1c684df003206840cf803f13422c5c3728c450b72106c4d0861902360464483892f0d6e018c0628c77021e136c334819511be15741eb89c6807f0e34023801d0ac63432018c617004313cc2f1401980020084018804510de00644b28393009625a405d897900da1b9c5ef803e80db12f4685403f808a00c4000886f003225941c98021017625e40f283f90dda195401f404b872602ec4bc804b12fa024437386ed17be19540f283f9007d012e30b8609009500fe00e814311fa00dc13980ed018a07544924019800201144378021006201d44b4845b09ae115c30c846505fa22bc4be839501760e5c16f897911fa024400c86ed0caa04540368925007e02b203ac001008a21bc01081ab12be00c405d897909760e34023878500760f3c27f89750dca1bb42758c450caa25f422e806d124a006447e8273082631c2022c031000201dc6288045000200c403a86e50ab200840d5887300ee21fc0298c07111609e40fd80e709d6224c647886909c2345443080a10516311407e892281cf18642ae4077808a000401081ab10e600c403a86e50ab23454430807709c2028414586091126323c434842d192d02b6216837880ef00c40008045004213840d5887300ea1b942ac8d1510c2028414580771126323c34488688143061c65e81fb040221fc0c2888a80ef01dc145829f0b9e21a203bc617015a2f3443f8af1111501d60008021008a00c403a85ef00ee17f444740778c2e18540b84075808a000401081ab10e600c4270857b09f212ec05d888e809713c421585e2808b008405d803100ee15643728189071a00840d581810142012c3498655008a31d427086190c2a250c27d855f00ea024445f81e313f501d601880770ab21b940c4838d09c213ec2af8c830bde011401081ab0302028436a804b0d26195463a86c71246106c03a81e70bce13ac162894d01ce22ea0f3c6190c2a023c46181e383de1e5a03ac6190aa601d450540a1871a261405081e6830300c40c4838d00ee15643728021035606040f181e79a1a26620f1c021006201dc34986550ab21b940c4838d0302011463a804b0062079c018802103c612ec27f41e789fe) (ReplayFast.packedGroup 6 0x1aea19ac74f057a1db2185c30b0e4d0806166823f031a0cd405881cd040216fa2b3c4a501620bea2b2cc7110ea03b22b1c57d15a1158607c80f70f8915560bc81ba843f131c10f83a68aa700dc0da454d86220b3c42a421f838e087a273c18d0ee6073201ec00100791236273863b0c7a212a117c3590369039624680e481eb03d415c822e83b311c404681d88213018c08444fd89fa0e9a2a1c02b00e5143e393808d0e7513f628782fe8763070427e42a1854223121ccc39916810bee0df83b084bb0cdc12e426b897a09aa0f7c1ef05f500c61ca803081e30c8c0784541863a1704312453b81b21fd229bc02b1a8100ce0bf8037006602b2015c029005500f60df803c81571d2c0558730829b05343a5452581561d22260c4c10c19148e017836a829b053439845198f1e18dc3c942ef98260bbc0f94515965a2cac3008b1e83bb01c41b0839e833313b427f403d8332077401e82fe83bb094c0cd81dc833f020c5c0417382e6067c5e44319992a06e2081c1030631144e0da89390339142602f80550371141e0988c028a0701545b944ff8b0a0d142ae44fd8026025c04344f38a66150a278c4f10c7a18d442644f1905a18c441944e7905a18dc41843db87b61e02271c7590985135e017870c8987130c3c144d5814a1c8406b8754899b0afc2f544c78a1622421dec4cd077a131c40744cd877a0afc15d87f2898f0af43f644c5863e04b417f81c3037e1572261c7910b4a1d5a1dec2b907790c2619d8308898312a42e644a5837e08dc252402b805602b2049c0ed0026024c05644b987e21662253c01107e61b72252c31f0d09025e0498096894714dc2e542af84a20aba250c1bf047607c224fc7930c5a1e52247c7950c621e3a23cc76f0c6a1e5223bcbfb08df15442c24465801e001c076445d8afe08fc2ae445b98b206da22bc5230ad1032e065821c88ab30fc44a4097812e004a227c5931a4110ce04f8c60885f11a42cb83f68843185c612424f849e0da2206c633108d100e69d810a851308f4164886705c60a221f6c0f510310f8e19d8158858308ec16043d78a66161a0eec52103b90bf612288c0849f002c1fb40cb8196018c0874247837e08dc1234201838a041204cc32305fa093c10080ac812b025404c801285fb00e46078a5705f901fe234807f15a10f5612280a084030a1c17e40bf8646122410080ad007202fc1b584cf05f90f361bb83790952001c1b343c786ca0d8c0038af6878311cc06c804b0df50a6e025829a877f280437b40ff8ba60cb407f82308613190c0ac41dd837e0b8c12881f303ba0c221dec2b5056e1fda1ddc47d0c510ec611b81cc87430e8406b80db0f650e863d080d90ff50e36130868302dd0e1e26685070969013e0278cbe870b3344312437d890603b21adc31d0b950d5e046865b08e10d260bb86c4868f0c5c0a043458b0a14142c340b1816202bc009810508ed0cd611f8321837200b40d9431984a22cd2022c38d00890c2611d8bca85fb0c8c3eb422d8016001c08742038c2e080a0efc00103bd04e6239813882970bac0a5420b845a082a0c2c331030901fe1db807e85f7025c32e42658002099216fc33110c50b0e1298598858306fc45342af8c2a226a149c27705ad0a3618e85b285070fdc36e427f8c12181414240bb87d602ea12ec2c504b908ae115834684f71214438427986362342056c489015909ae1c78aec84bf0f7c1f1877884bb0634611409f801a001c04f42478a76172211cc6af0016310a0f6cb6303da0812117c7470251037618e8624817711cc06e80ba844b03dc38341ed8d9e19ea0efc1df03da0bfa108c3210fba22245f08525096908260308378840f141427684b484070bdc30a82e9000209fc2e641eb806607ac13d8224840300d4143836b09a618a203fc50700fe0e9a0ffc2c7184507e626e84bb1949079e2098cce83cb00bc1b2404589be01120f1c4ef03af08642ae41d58952178a09cc0d90271067e17982e504fd065e0e786a0807b1c1401e4189801632120c3c415077106161618c22830709144334181861a1bda0bec2450b0905ee1c4839514c505c617482fb000207c2070c2eb01c1050e12282d50669049e54783ad161d048e308891481430c4405040fd861a0c22036c23900d903a6182893081cf1bdc06c812281cb036c49340c186920bfa05ec52f15a102ee0938a01080502b6191814481430b0c1e64091890a143203bc24b05860cc4153407597222da40eb8ab480db0ccc6274067848a21aa028c31902e619dc5e4404d84960c64540404b8ce21b3c2004047872a12f400e835b18ae010602089fe808b12fc27d4043805e156a01fc47d0c4d00c6270857b03050066277855c800300640188381192a00c401f800110fe0e544e94031808e00fc00c81a10062135402589a5008a010c4dd4045803200c426a804b007e01144eb89d3033e26242bd80470342269400086190c2a0d4c1cf804d07520eb42a281ef1161013625e801d06b61af45ef86610dce0f9c2808499023617bc227890a808b006401f803109aa012c4e9819f131215ec000861908ca185c22b8511008a0efc1cf89bb075620d462c8582808b011c00c803f0062135402581a1134a010e08c89330236242c2088bf88063011c00c81a10062011402684f500961e1425b8067008615bc27d86e717be))) (q (ReplayFast.packedGroup 6 0x114c203879e822706d40dd829d02250f9e3c786390edd0f6e1ed838907062ec21edcbab071e2ee21ddc54701d613542718b22856f13343b682b70ec50e163128be1070a128a026c2c500990ebe1cd8d528483104c2d0417b84820e3c0bd437d96ae0e0c5a94347946a0e3c51c425b84b6304a183c30702450c8655f83ad17310bb626983ba848309041c8838314d90906532838b174d08d615e88d681bb11f406e4225925a0df2106c23d0e9507de254876082eb2cbc5ae81171741059600285110419055e07b80f90f85040e2678586816320e41ec883c80cf019c31f40af80ce0f9a03cc06500ae0e7a01ec18d111a08dc01e8235048205d411280b1063e0c4c17481f7037e2f2417d84c702ca02bc32181050b46040c07580c902ae01e40b4425384b60e7a0bac17500e206d20b2c03d111a08dc11a8225063e0c4c0b140b185c608dc17d818d059a142419080b102c9090611b803d046a22341128241063e0c4c0fb81bf1792094c17d42d5893611a2129c33704a61bd4039425385d2131c0c681b9059a058c0ab80af0c8604142d18103081e03aa120c88d007a08dc11a8175113e07d2081c4eb0b2a040c2f14165831a31e419b8165185508d611b803d03ee06fc44682fb031a0cdc11a854f0482146c45e82530842131418982ed05a90cbe19787ae860b1c741ec871e85db131c45e814f02d2055c2d1849d0bb50b5619b8237007a07dc0df888d0482146c2108313046a22f412984c502c5096e21f8c54848314b444c403d846e0bec03d82ed025a0c7c1208305069200f2120c2ed0482159c166823705f61424630424185da090411dc2d504b608ea197c7bf0c5e1ef2182c5110a5a001401e42ed846e0bec0c6807b18ca1a040ba81b4844b06fc29e8bca83db08940f685f511ad08ae18286b30df5084623e82108063007425e803083e30bb411541c1863e070404b81f0862b019c3c642138426203216ac84f106218cc425425b8c5e18ac416423b906618e442642138c5e202a0f9c62f1085066e31987ca818f031c48641658bc211620a6caf5055900f60df83370842146c11d81bf066e1084236819b007a14840f940e5819203b2033c0670eb603940a6863d0edd056e16681070b590506166856e81cb084c07283db01f61cea072c25904b6084c0e580330772166c0b283af062e1e1c06d83db068e0b540ad886d0e6203943b3874b0662177c0ca832f028105360a6878e82830fa40a081b70f1210f402b854284bf035c06d87b884b7059410983af062e05343c3872707b61214312859b01761e2421e825e8427053424741658a3205360a685a904b616ac0a6c479029a126424f886d062a059410082130b661e22109c72704261d9a1efc3d50f750c2e4848ce0829b05341ed42df891a1e4a0a6c14d093202f44648168829b11e40a6815b093e1c9c16f83df093e0b7c221878708ae1e520a6c731029a0c2c16f43df887a1e22185c49f08f20c54245830b01b615c2185c479124e15b20a6c14d0cf219bc18542df87be1df2120c24105bd11b611d8bd288d70ddc38784b10981084e236821288af169405d42ab85c624720a0c2ab055a0b8c0ca814088a7101c29d44499062174c408440781ae036c3d6421381f2084a1f4c46b03d90f563de85d30f550cae3f5832b10210ca623986e085e727f422942af86520bca098c131055d095e0678256871b04c425343858c2e0e12011c02307190bce19787ea85a31214302853508ae1882148c195184d09f628787808463144400280d484471224568851d0a8104d620380d480cf04d412c8067093215340b341978af6065a00dc01b02dd071e048801282a70e6c27b414582f21a3a097c46f184e161a077c1c7044501a60c7806f00d1038e097815281970bcc0654091838a353a033c0ef0892019c2d383d5091d019e077844909e21d2c048849902ca106c24c83db0b76038c2438731065e081433d8667021a03dc1688311048a019c17585c10c1a111c27f858509de06e40d9806b00de09f40908145012a03441f482310ece02e414880ab15b9170665085848b77169c2474449893e024420d84990891038e168831101c5024604887888b7314ac2c3409181de02441ed88c9093e16ce1ef843d0ef9024624783db01221462010c0210d75038e07182eb00cd03be27880ee84af165c12b45ad8bc2192a2d5c8c907b514360d98321119d13c609a875a864f0c9c37b448d8ba61d9a09ac135091a056c393448d87b611e418e84850cbe13c424683da8287174c410413587b604d418e84850cbe143428c4135826a126423c849f0286123a278c50d09e116a605e83da891b197c24641c3838615a22d3c50d090a0f6a091c3290245168e17185ac8b43031462d459f91a612d22c8c50b18b1076618681d889cf0cdc273403386461224574803283c307842c8445388a600fc2d7851d0a5224b416a82450d4e31642c2459d8a5a161a2c5c0b51a4d160e2da8bb2856b0ad41bb45818c260b5a15ac209056913266148092855f06fc19b82ae856b13b464a822084270ad410984e4871b13241c6457991f6215c08543278af219b2115c303064e08aa2bcc6d3178d15d606d87a68427035c10941438622050a06fc0df028915c6221878682d716ec0b582c70a5214742b7c5690c19112609d84488adb060c3b3456b858a) (q (ReplayFast.packedGroup 6 0x70e076856504a2070a03bc37300ed0dfe229837e82b7056c258837685cf0094373812597be302c092835c84cb0b9c17282e1036a09940dc448d8312310a245c43110a912262c2845902f5121e51c8389146d11f623e8391071e297a23eca5b072a2e5a23bc39116a5048e15f812283ef11141e181f706ee05ea0cdc19b0f9d116e1c88a7488a7114c23444518f6e035c0c2c80301b21e8a03bc07719f606120ecc2f303b1113e6258c3f0c19111e1278bf688630b846714425879e0f4457e442382f611041b4424984360922210c58301b90f5e2c2858707ae352c303817a881b34dc20644178dca0e02206c3730559100e27082950be616242eb87090d2a013a09fc13f10b50ff6003836887cb29e41c58bb687c32124206882887bb062448484028493153c1244303861a2c1a091c30302450f6e2be8bd487030e0427d40af870202ba1aec38106b90dc61c0837087b30e0428043ab87c21df21d0c3d90ef90e461c8877c871f0e3c3be438b87161df21c4c3890ef90e0e1c1877c872b0e543be42f597fa0bd2100c24b040107f627081fc81970bac065432b871e1082192c32506550e7e218844e81bb037418a414b925a0c52065c14b0195087e041821e87271f3431787ce86b72f841ad8620862706fc189833305fd0dfe27e8468866b0cd415d82bf0ead0df6292872e86df0f241d340ef887e324420a877d1aa603ba1b3cba506f50a06140877c86af0f943be4355855e235a1a3c25f0f490bb638682ed06cd0c1623e831482d32b440b442fd899e313217acd071a260872179c36f0ef90b76081836a858f0b7c3c442b5892e0c520e7c52b039e309a0e9c46f06fd074652e8b4b022a2c7a0e7c8bd116d01d603a81cf1562074456541cf839e074c5bb42a98a5e0a0e3ca87930c5e1dba140cb8b14b60e2c5ca415f82be0c52100c2c7050107ae081836880cb01941e5417b873e05ec3be41e186aa1df20ecc42508a2108a0b5c2d70365037e18d80de82d32f8c075416785ea0b740ec415382a617c42fe8b3282a72cc42fb8b36818f036439486f680630c5422080308067111418a4031862a24b406384d500660c5449680c701d600c423e81670c4a0c041fe852904f6054c159844508760d8c0b4858503620d1c1c88395165105a63da86f9126220da0b3c60b02a5056e1bc800d001e0a0a063c033062a27f449680bd15a20ee40ae848302c214742d780c7047e11da063c323025a18540634153806215fc18a8585047e0bcc0b5844102a6058c28e8033062a27f44968615025a0c8c1dc85af018f0cf40ad80ad11420724063415b91f607820a9c16b02a600cc18a8441088a00c42bf851108760bcc3c48585047e27f4496815d01d6059c0ad823902d20e840f580f916920e3c5a641eb87b6035c2ba4169963a2c84586838f0df1059e3c480eb02ce05a426a859b01de0444306415b81d613540ad416b806214bc2bf4153862a1104222803106c6181c39183fc829b168c0a6403382a607ac294851d0ad214c40b58031040200cc5fd82cd032a13dc0db84450a6d08060a9820105e6058a100c2cd02a607ac297853102ba028c0b5844101d6057c294851d0ad214442af860d088a10ec2cd85af0c0e1e245d984d9040205a426a8a951642105c58e416982d21c6c15d871882d302ec15d81690ea502ee3b580bb0e9d05a615d873d06ae1cca0b3c7b50ed21cd43b883570e85056e0518a9514662c8458e839307b9054e17e816702d205ac0f5853117f6120c01985290a3a15a401882cd02b606540d981b702a6111a0f5c57f006300c418a4141859a0432018c1eb0882111413d83fd0c0e15f428e8529125a0ee4075843b02820aa415a803102f608e41be878901f21d3418280d701df03bc5958383165103be1c4845a806311140f583fd0afa10ec15482b50a52146c2a8851d028211f431282e705ca0b84220827b0c0e24b41dc80eb13fa18541d088130df203bc10e8031119a0eaa077c549031e12140868517021e125c07785db05f1121658883d115a50aa60f583fd0a5214740a08441088a09ec303857d125a0ee4075843b13fa0aa4242817b07421be400c803182f606d428688cf0c1208b42438b0b161e2c4c0188b08890f28dc5178a310b8628ea242c37319be06d400388ce87b71f843ce87d10fde0d5c3f642a983d60ff4294851d02820aa21d5c78907ba08e407c8a8e85531114281843b08fa07ac31282e1007e0ee411c875f02c507ae2208445087627f4496847d0b6e16bc302860b1a9612142b1857d01d62f8417182e103d61e241d581a7189a0aa41ed8239090e0c2c1e14487860a0df420e80f90e9a035c595845b871e2c9a1d5c17b06b20eaa0f5c47d0afa27f40f5835919220eae2ad8363006a0f14285845a83d711f42be8be10ac627f41d58bc5078631640f5890919c206da1d5c3a101d627f41ee80a3153a2a5c1d58770890b16bc2db860b13fa24b41a2858718b2143223ccad10c460ff40b4446d95be0f445a540ef874e142c0774365886e0d920fec6ef03f9116603083ca88af2d3c592811514c1054e0d3815288a7021417f4443838a2eec043821d179e2f442c8437d86fa0e3c1c48b50887b1f3c31587cc83ab12b40ea410b89720be40854421875a2dbc59d80ae880f14141af855c87d31e3c3b786330f290f9e1f38792853b) (ReplayFast.packedGroup 6 0x434152855b0c19050e0a1811502360e2c5a54241883a0e2452341438412050c08b8237948e0e24522408b94da17bc27c86e7181630f404581430c1629c2104c48704120e2c595420195d609040f3831b0402112a104c395090d07d61d98606838308dc1ca8476828729741c48a5e826b04d41c1838f173504d65cb8389172904460a1884e811f168c0e1407599be1612027c1f500ea1cea001c003009e29bc1c48a74809f0e541c58bb48007000c1c7845a802f001c0068ad101f60272001c1c10412279c17682ef192a2e1c00186ab02222d74047804f0d1a302c17a8135084e129c08a83b515d62cbc5668b7d08c6005c25b84a902de0dec12c846485eb1aac5ae82d50826045459742ef84122eb20e0c209175a0f340e0800706f612a4253836285db29d4104c39514ce082425383c70412129c5758a53097e10b4524842b011e109c07281350836221c00183b51442325400f8a59009e1a34605816f04b2100c53f8cb306cd08261048a2d1a960f4c53e42d586f20ddc25483fc85830e740f242a186da08740178d2707a22b5a0fec38916362c4458c81ad0362087458a8b1f192212fc28a83ab03f9087610e8389071e2c9a10ecb2b07062ca203fc07f07120e54539407f977201fc1c58a7a80ff08745dc807f07062ec203fc9f313e200bc26b808300fd08765dc808f07062ec40178c91177e0a845b0807300b22e2423c861b043a06c45d182ad0c1a0a3c2ff881c843b023c2b9821c85430e0c6668bb084f3168c16b416d8b7e05b42df8019055907ce0f9884484b70b34116425796520e5451a4169860a05a2112c5890449094e129838f07062eda129cba907122eba123cb8f07122e3211dcb5107122d4a11bca43071e291a113ca79071e29a2028c05105ad08962f9802284430e843c0421d8b0e1e3a10bc3ab0f1d085604981330e2108460db81bb047e2fb203dc07b062907de5f2831483df07dc18a41e988460c520e5ccd90629070e501831481df03bc18a41c186ca0c520dfc25b0629064e1298314832309e418a403f807e0c520aec8d10629056e4fe8314829b2f9c18a4135892a0c52098c4410629039621d8314819b10e418a40b582ba0c5204dc49d0629025e23f8314812711ec18a408389360c5203fc13514ad01765ad83d115c5015602a8391071e29ea02acbb1072a29aa015c469081e0392013c315004e0c7c23f84a5031a063c01582c100aa125403f805d0cea12cc30b8083086e0e340764083862a185c259849505820c7c23f88d1071a025a02ec8b30bb2017203fc31500aa00ac4fe8027031e129418f8437087601fc2a382f9012e03b44684055862a00ac1608027063e015425081a304b6128a02ac0270056063c18f8097046e06fc03f80550fd101fe0c8852100bb0d242934055842e1612015c3150056009c0c8821102c20fa2015c315004e06440c7818d094a058418f81bf02ba04b41de82d700aa017422f846105fe08541d883f3019a0fd42f6802a80bb0c540ae8161046e009c0c68191031e129418f847f00ba3304312823a80bb0c5416b83bd063e11fc096805d021a2fcc24a88d10476185403f405d862a00ac24a8435087201cc18c4055862a009c0c6816105ae0ef40c8818f046e0c7c0df815d08fe04b417582f704ae0a8402a8507093e025c221808305a9015618a84a5063e0574468809b012e09542f2802b086e10e402e807308f900ae05a8788804f0584013802b0505009e18a843b02c211142208237004e00ac1eb83e8804f0c54013844508720c540ae8055021a05843c482d7077a04c2013c315046e1294015805502c20c7c0df815d0396349c0398c4304420874007805b0126026c177814d05ae18240d7843b00921e240ad8177004e19fc1c1855916ae2e140278bb882ef2d4c5d8841d174d056e1c783890ac22d420a6c315063e23440f7858707d1024e18a82eb001e1294015805502c203b422084370816105416b85e70b3208dc0d981770a3608ea02ec28718aa1b12015c05502c2017416b8093029a0c54015831f086e10e4039800f08ca23440f78ad0829b0c540b082d7077a05743c4810d0263179c05a409380aa058402e82d7012502d616f8561169d024e11b81b880bb01740498315042213b4241815d06ea1294264849681270c5402e8211095e091c241861508fe04b421d849b02b5017618a8247090602fc568831f08fe2bd4222817b005601cc007846503de234202ac315037e057419b81c3048e01542418211017e017401580b5044e13b40bd405d862a01540e182110bbe120c5688131066e0c7c0df847f044a024c46881e9043a01740a64055862a070c0988337025a06fc18f847f094a0bec25c8385062a04c425282fb111a091c11b89fd037e0cdc25382f50c820ab40e0831f00aa0bb40c941c1863e07040d782ed862a05ec12982ec89730c5402e84db086e024a0e1c1c3013600f20cdc19b0f8d02c605887808387129425c84c1062a04b419b831f007a14e422081c2898b314c35444c1859a12e60b0803d058208ea21fc43f0629129e21b831482c3058418a44a39a0e05ea0ebc1d70a19081e2c2820702f510f621e87ca893f12940c7801280f7020c03d8be6893317c42fb8b5e892f08dc3bf435787d60f02058c357016103f607e873a891f216c67444098c561e3a128c4090771)))) (q (q (ReplayFast.packedGroup 6 0x66e3c4824502fa057c1a2848d02ae162c0958560830b0bcc3c440b1984e02c4118841882ef2b3c555841d159105ce20e83d115fd05be1038586829706440b140c1869a03020a2c19309a206844748beb18d905061af81d6827309141678173027104fe0be8429043904e6122831106a20bac3a28c6f02f9006e25f801a826318ac3ca411f823e0b6c131412b859205b2072c15f0219036e06d838b07222c0206dca290706289a058c00307e20fbc225409980061e4a045c003050501fe2af8467045a2d845a18a4f0fb62d6a03bc3eb08e603641e084010da219ac08f80f90eb901d6224835707a9019e0018781017a0a0a030c0030c0620c415d834104261f0410280ad01ee19ec069854a80b701c42a9405586be23942f1404d87a62bea019c30f01cd00c613380ea805b024c1e2402982de30541c04023884207da001c04d0c16182401980e50bde07bc2af800300460dcc0148055005a01840e08395044e00c414a805a80c30614011405b8b1213742ea86ad0dd607e2018c38f14a900b6026860b000600b45d781ef006204c43ca878705a616943ad402d80660394011837903de0394019804d004600a403083911456352c1e98a76805306c402d80748047000c019804d02f6026410e80290c16094c30485ef00ce0e0c1ff8bb90b12008c0164067809a000c0bd80770052182407281770f1100b60148003009a05ec304803301ca1e2403b8177035e0e0c5ba402980660e24026860b000600cc129817b036207bc2af86090bde0e3c0bd8bab048e137425d84f90dce1b946058559005206a46938b8302562c02014c029005a2b046068b70800701343048131006607bc0a080b100fe2bac2af860b0bde036c09c838909ba29c452884bb03f2022c37482090e2e00e452b80030c36019a09cc1ef0162013406d8131028229b402681310066050409c81eb14ae0da411f84810afd04e60268609006601fc072813f04821e2206dc04d026200cc0a08aeb0c160e2c1ca8b7507ca01340988033028200c40728139041200e40a58a5701b6000c3c4861b01f2051209cc033009a182403f85890bde0454130802301b6036409c82d3016a1c620bac2b502b1052e1008142828b0b343b2414183620bf42c3413f809a039412d4139809a03940a040db83b208da025c3eb01b204e4239804a81330134019813105a6079a03bc04d006603941668238809b026401980e5026201340bd847d06e61e2435581c1022e046407b80f9049a0de4387885b016a0ab43e2404d806602640728175075e04d403b82bb027e055c02b81311a5e33840398239043a0f0c0168189016a0134306828504e20b44404863301b5013603b8033013203940ba83af026a04fc0ab8d2f0686015c0398189016a33840a683a304720ce41e182bb00d604c4302804d0f4a031c402404d829601342d881ff052214fa03bc13f013200cc0728175075e055c02b8077026234bc6708073047208740a683c3005a062419c80b5053a0514125827f0b621a1c1c3413f81ca0ebc0728033013205d403b8131026a045c10e81e70296079402c885b027e02d43c483c3033603cc17a856083cb00cc04c8135022e33a410e419b83360f820c2c0330d5500de0628037002505d6019822082af07f411d4143845a043405a80a6813300cc09880b10132079447886450412050c26a80b505d9026604c813102ae313425484ab099e11740814157813200cc0988aeb02ae15fc0ba81b682af0264018803302622bac0ab853307b606ea0abc03302622bac0db80990b0e039404d8083030a00cc098815683b30e2c1ca8b5682eb026404d8083030a00cc072813114ae07d4267803902ea12c4389824f040603520bac51f089e309a0abc20f09de157445284ab088d0266019813115d60264648860d0ba205d414288ff01a600cc0178d2700d6020c072878900e6310c02c81590ad60eac0ab811d0cc61b4c0ec41758262026462684cf006600bc3c78c4302e9079e2328ce882eb01cc23285770ae605d204cc21703ce02c401980770262050c075809907d1079e10b80b1006604c40f382ed03d2082210bc14b00ee0fa20f7c033042d07a605a84d4833703dc0cd418580ee2ef2058c0e5026200cc16a40778066039409881e905aa0614058803303820614019813100ee052c23e8117023207bc126ca35071e28e20f7c16101d501de0af80e50f12158401980e503d204c403b846a83d306140bd803302622bac0c280b10286303c0b080eb18b60c44126418583de00cc0728131054205840c283af03d10a860b080e5006604c424783af016200cc09885bd189a087409a811705f607f61c7838316ad07be058833103de1aec0d380a083df00cc0b0833101620394206813103de113402c8073005e07a20f7c161026203ac058803301ca103411481a709aa07f41508b2a83d303ac26a821c8163039401980b102be1232058c03303d202c40af82ed01ca0434198803303dd07a60af82ed01ca0434198803303d207be12282cb05c61a740bd41e982be0bb4072810d10f203940c4816100660f740f7803f0b6e1aac0f442ed81ca00cc176418581ca04c46268c91095a12a42f6860c81b7061412c80db08a10bee10e811704750bd613882ac85df161c2c28345020613bc45e80d50a89050e0a1820885db04c457581b70312) (q (ReplayFast.packedGroup 6 0x6c001809306a601dc11f824300ea0134288852f0f5e03840ec404d802e000c01785e700360e74122843f03ee05a416b8456808f09141a98077002e0e5c001804f008e022c5688724808f005c001824505ae0e741218359036e0d4c1cb823f087e15f4143804d00be06745d28047048a000c29783b900ea038455f404f848a0d4c03b823f002e10fc00180d30afa0a1c027852f004602fc27b807501c2069455f404f80060cbc05a804f0321034e0fb808a8127091400182b68037006c11f8017087e024c1d18073008d02c6001822b03e5024e00d81cb0a5e011a02cc08305ee10ba00dc2430036028c05a82450452048c00b404183fa209a00ec01d0081006e0238059005e005c21f855f0e6202d407080930162006c5528aab154e28540d281ab097a00745518aa109c20e04135802903160a64093401b802e10fc00d8a1f157604540f68a9a80371e2407c801702f6000c2af801b07b217dc2fe80d3070212f456389211589034e11f84d909c2008c06980eb034a2a4c08a8a18803708fc37386e5181615642e780d3034a06ac50c8aaf022a006c14c8a9281a7286c559811517da065454a802301d502c600b855f034e06c41cd8ab315762adc5528ab909d212f402984168127005c2af812d0126045c08d8aab154e28541ec81ad0dce04945504093856602d41228017087e000c04981c301ba0b8c17080eb077a0a9c0d380b081270acc05a8243002e10fc049839b016203ac33e802309ea06da058ca1302322a3a049c2b3002e05ec0d38093151e2a4c54d8a97097a075a049c0b5005e005c21f800301d605a401185b50afa13dc01085e680b300bc1228789047e090c00b843f0006051c24880f7055e058c09480ad077219ec069867d0cce193446b811d056604b4035817b036e0db41088195083e088c1f5880105762092027c0d306aa0802023c245011500be0668017805e02940de815f0006073c0418047037a08840af848d01de024c00b800303060b24174872d055601640ca8ceb0b0e33a40584047810606f411080ef030a005c2dc816102be07d443c818305920cc4050816505c60ba4023869d07ba062401681ef0186167c02781f107de035405580da808f020c0de81f503060ba4110801710f2059416480ef030a024c0af800305121cb41558373032a178c2c981a108d202e409685870766011a0fac1bd03a3057c00181cf858e027a0dec0170412161a0d0c1d108260a020b3c00303e6209a09fc23f048a090c11480030e761e0419a872708e219cc34c830302ce06f43a040e1848609f200bc24501c2005c6a5820a802f091410480e1048a005c10284790115038601780a5894e1e1a039c0030a5e09ec324857f174a1572023c37d01b5010e00182830e961534271402d8746147c016402f8106080c1fc8003008e123c0528aeb00860e640178c4306d2295c0398d27095212ac39b800f02c60c240ba855d067209bc16b83bd009902961108203008e06841e180a51a7e13b40be8208814b080c02381a1078614bc1fc848f043a04fc0be80a5048a000c167854d06220d4445280e0827f000c06c832e827304e41a340478106080c1fc8003041e08841d0809b01de13cc10385870b7205942978283042615442a681cf0a8e03ac05284e303ea04fc56c8257044e011c598421389fe229449c8aeb02dd081e1fc820f0006091411f857d114a0a0c2408206841f05f4105c57f0413000c154822081d30afc074418b89960b9a092c0250249014e029818a840f0c141ad409f8006027a097c23f025d081620880ee81eb0cb407a420383fe0882100c3930f8d07fe00180bd02c20a0a0fec62f108907e640f862f1041047e15e823501ee0b6408f41e1819a07820f8c23d031a122a0f7c87902fd07b6075827701b906fe03c8c76826704cc22940ef8006112a04fc09f01de158404fc09f048a04342f3834f169e04b4425857716c1027e2f3810d168e027c1d481bf03da06145ad8d4b02f907b65a381bf0abe0cfc05786cd02fa1a940f681fb046506fe3c7857b16c1027e08685e7013d065e29182dd18aa001c289409f968e2d842bd878f02fa1e040f681fb02c2027c55683ad032e2d540df8b4283db13fc05c84ed00b9027e219809f079601720e9c52f0386087c61f40df819a074a04bc09701bd03a6074878683d71db439280e90f05048e00180cd0f120a0c0ad87310f261dbc091873a83d301c4037801282af124407b80d908e607b416c8157126217d41934125899604920c5cc450ab213a40c541e7858a03aa0f2c27501b9023e16b85cb011d07663cc81f10f350136212804d173900a625f80288317062c07c837083af138414784c50b9d07062bd832a82931ad40a4419b87d611cc1ab80d9053620ba096c19b05720af4096875b048a02843b3419b83360ae43b3419b825a057c398812d0f1e0af43ad887901421cec105820c830f04c43c3813b0eb5055e1df8328826b163438a857e825b0afc3b74021867200842ab4017802e0882077c3ed0f91005e00b800302be05ec0cd83e6802f1e240bd848d02ae066c00180f7087a05ec24681570106000c2258017025a058c01f80ef022e04d41648560825b061c056401781f61854670801706160edc0968250833707040cd80b5034313cc185419b8336058c05e81a083830f0c29781a18116) (ReplayFast.packedGroup 6 0x86c23785870a220014001859d03be092445e81b306260b5a006c083002a005c23780190b0e144400283450b0a026c017800300360e6c06f8d07001a10c40dc81b5074e00042688c4b08d2146c273858f0386239403685808037007c00c802f0006006c0ad803d0f12179c01c401f81060f8a00dc01508de00642c38511000a026c001801b09ce0084016803b00462ecc00f83bd05ae0b7c5cf403b8106008400c8017002a0d142c3843f000623bc2a284cf02f601c41848561002e07ec21f804316b100b60418015002e006c273802108de00642c383450136000c0168545099e05ec03883090073158416f805c805b139c28880050006008c5d9801f077a0b5c0b9846c803f020c30a8333007e0c5c00f4021805e1e2200fc58f06960dfa00dc01508de00641a28587005e000c2f380550512013c0788162803300542dc8017003611bc45e802d00320db427985870a2200141a28585013600bc21f801f0042016401c821b0102078c01d82ff073a099411740398106005400b85870a22001400d812f013600641b6801f004230fc0ee802d061214bc0178789087e000c03484e700261f6404881630112153404f856109320f7c08884c30279006e041802d00320db400b80150b0e00bc3c48511000a0d142c2809b087e006c2ae88a509de0fdc01c817b007607a41d2821500b20bc415881750ac202ac465403b802e05ec03d81e8805b00641b68017002a161c297802f0f1213cc1d48585087e000c2af802d09d6154446e80b7007200ec02e8499008a0f643748661002e157c057404587a22b8201dc41d002e0db400881dd07a22be45818b0503822a340ff809c805b020c00c836d002a161c2dc8511000a0d1404d88bd096a13fc1fa8469003e008200cc015002e0064017839b0b0e14bc2798003005a037c6838007036a233c2a68282805b00540cc8584803300542c383450b0a00bc00f802d007214bc01d8045003206ca022c003011601060af82c9039d00ee0bd852f035e068c15680030116057c0e74039802e00542c3852f09e60e7401c803b036a06e41ac82cf011500ee04185870a5e16e42798511000a0d142c282ef07ea316201cc017087e00542c3839d005e16141a280391272157201cc083000208c445283f6806706e41328273059e17a2016c083003e005c0ee80150b7213cc2c38511000a161404d843f08de04bc45e802108d20fd4184802d073a0a1c01981b503720d64139854d029500ce10c818f038d00b6041801703ba04bc00a85b908de22f42c38511000a026c00f802108d20fd41848597187e00bc3c484f3087e000c0a6817b10be01ac03781e909ce025403e816311f20ccc2a6809f05fe05fc2b083df060201242428b5716b2031c11240218106005c09780150b0e14bc2798585087e000c22f83b7074a0ecc0bd806f03d20be412a854701a2153412e8097052619f40b181b3067608640ac401f802a161c297802f0b0a000c2f3801b05120a0a00dc00300990056020828b002e006c1ce8397005e09143c48243087e157c00a8021148a291c26f802d18aa28f425f83810dca156465e83d1147e28940d288b914822854070801f016a018412c8028805b005c00d839d002a00845238397148a21a40208245177a08fc121843f00060d8401a83d1079e289452580b90afa02044528147016a0ce452481db00660cbc52685f7061e031c30d88408043005400b801b072e091411f843f000600840168283006b005c21f800304f619241e48072805b09141218003050602fc05180e11551008600b843f048a006c010802d017e022a016c2450752019a010c0150082005c00d8245047e090c21f800302c6013c395802d0abe31540708aa10fb62aaa00ac041002e006c1cb802f048a1e24121843f000603dc02380b5009e1cac00a8115023200d401d8c5501c2011401c80eb03ce0dac2568020808b046408a80170abe2a4454d8a95008a06943728053152500ee01782450f12006c00b8041087e03dc02380b5009e090c395823f000600b201ac2430e5608fc1228017087e000c01a8a9903ce2ae200ac017087e091400d802f0f1203dc02380150075011e001816300be080201dc01b002e01041ce8397048a08fc121843f000602d4027872b143a00d6070802d805a01cc1414015805e09143c480f7002e006c1ce843f083a00cc1b08039006a005403a8a1f016a0382019c041002e006c1ce8245047e090c21f80030066011c05a804f18f6288c070802d016e01cc62d832f0076036451d4047802e10fc0018163008e0802019c01b048a00bc00b843f000607541b5803302c602f41004033802e006c21f802f048a000c0ea836b00820d4c3c4823f048602d40278c7b005a01cc197803b006604b40cd403b848a059a00ac4df01ee091400b855f002a0d8401c803b006a01d405a80e1142e284c12f802880eb000c0b180ad0401013e19c8174809b229438a404788ce2b42020c093002e091411f8325000600bc3c48229087e011c0208843002e10fc017801b073a000c2f383970f1220542e980f9009a01fc29781928083000c02080b5065e02c44134041800608040208825060e2102023c093000600bc2f3801b06a609143c483eb00ee011c027832f016a080407f81f91021013e00d8017087e013c02fc0bd017d013e01782450f12))) (q (ReplayFast.packedGroup 6 0x50a004c001018a001411f8017087e002405380b30aa9002600b843f000232dc002823f016a03341fd8911006606ea002c003000a05841418007802e033405a8001087e056c05e80bf064615e40df815c800b00140458017019a005c122858702fa057c0028001087e000c07281890592028443c88670e16151c28683dd05c60a9403184ef0216309c00680070ea204b455e40078002039443c82c9002e09142c380a10a1a0a94433815f03121c2c21f8003000a151c0be84ef00c60b8c0858c27001a233c0dd806b06020f7407988430986031c09c8a9e800b000400b80cd000a091418b886701c9001601a8001002e0334365815b014610fc002827d000e029c004800b02b6028c00b80cd000210fc008800f00260054543811b142100561e883d3002a0e5c0328ac2802b287408d8ab880270b041cd8a8907a22b02008c01715762a2c08d8a1f07360f44564400f804a005c001855f07b212f43738bdf06ba0364392400b802e157c5418a9b07b21bb432a83d115320e6c1cb8a13003a2a5a004c15b006a09f4003800502c62ef4051812d010600040a88017019a1854182843f00062aec2fe85f7157a2afc2f3839f026a0a8c082861f08a5001e00b8001019a08b4004800502c600d40ad80a3000e002c2bf85110a3a072400786150519003e01a813e800f005c03880070012000421f8003037600dc0bc84d5066a2a52005c083002e00040668009177a1854182843f000615f40fb847906de348a002c017019a1e24159800503ee11e42cd800101e6005c21f80030e4e07ac07480ba800b0acc000816302a2005c0668bbd02b61854079843f000614740028009000e08b40e48297053e0b1401882ff0c3e13540a981ea800b14440b18005056600040a88017019a2ef4365803502b6028c30a843f014e119c03c810f052e004c14f82c5119e002c17f80870602187c22f82c31766003c09f8584801f056c01a800d000203cc00b843f0afa24e403581210cca19bc26a800302a604dc392400d802e10fc001873909aa054a005c615060a0b9404280e3038500160008151177a056c30a80030022002c007810105ae07dc18e851d03922382000c083002e10fc001855f005e026c00a85870b0a0d14288800500320034008800b001e0b7400d887d074e0f2c0bd8001035e06a400f80b709fe229402484d9095213ac010861502b611a40e480c9019e03046238789011e096401440218106005400b801f09fe003405b800100220d1400c83a7003621f42c38511000a161404d843f0006101c46e817108d2032401082c9005900860018163009e014200fc017002a10fc006801b0b0e000c237802b050600bc0008003008100060068011002e00541a28019074e006c2c28587013610fc01c846f005600040b182890072006c04d8015002e161c2c283450032003400883a708de10fc01580010042058a000c0830a22001419d801f043206cc00084d111ea11a425a859703bd00e60068017002a0d1400c801b10fa10fc00582dd0b0a00bc00180b709fe05b4275802d007100ae0118bb301d60fd46a8401b8106005400c800d0016003c00885870a2200141a2809b003618540ad832311f6057404b83a70055006e0b0808a801b005c00a8585087e161c1a28019001a00f4021801b008a05b41628003080e15745d283b8808b010c05a800d0171010e00d800d0032005400b85870a2200142c2809b005e10fc0018043008a131c02c8047059206a40b18339009a0ac2023c017087e00bc04d80150b0e144400280190b0a006c02284c700b20d1402381630672078c15340478036006401e8045002a161c1a2858510ce028418b8140808b00541a28585009e04ac0b140438036006400b80150b0a161c021804f02c60b24433872d03760c5c0a240438106006401e801b001a005400b85870a2200142c28345013600bc21f800308b2131c244819306a6040c62d8bc30226151401184550f12005c21f80030f021cec26a872702a602340258782807b006c43c815b011500ee00b805b01d9006e00d815b005a022a00dc00d003200542c38585080e003400c8017002a16142c3843f0a52065c00d8bed0d3e05ea00dc019002e10fc00a8585001a161c2948197000600bc2f3855f00360b840e1802d0f120cf405a8155014600ec16b829304b2008c2da81e509b213b40b78049188e00a6014827d02ed00ee00c801b002e0034016833d016a028c21f80150b0a161c2948197000600bc2f380398f020b1c15b8320805b00bc0e8401b802e00542c3800d0b0a026c017843f0006006c0ba81cf010618542888005002e058c1dc8323005a14340d981b90b6a09b40f483f7026500b619183b90c2a000c16b826905260bfc3ba80ac8037006400b843f002a161400685870a52065c30a8511000a0d1404d802f0006334c263848900b201c417f8c1b063a0c5c0b5400d8106006400a85870a2200141a285850136000c237800d0436067c0f1801b02b6008c2948bb303a61434625831704f1006e00b843f005e026c00a85870a22001400c800d033e01642c2834503c6086c001801b056200f402a401b810600bc3c48017087e026c00a85870a22001400c800d033e01642c2834503c602a4001801b11ea06d40d9806b00e20acc184814904020086001802f039d006e2c2834503c6) (q (ReplayFast.packedGroup 4 0x294003800d0f020584393847500021d6c27286710d9e000c3c9800b0f2a057c39880090f1200fc2cd81e108090006000800d02c21c9c0038781000a1e3c050887901fa0832002c0050019002e000800308121e4a003c0010006001c19f83e6800f001c005800d800600041f3400b80061e4c00580cd02c21c9c006879501f600fc39d859b061a129c3c381810ce21b3c20283530f0e0584393812d01ce01ac164847c801b0004204400b80021e3c3c4815f02c21cc439381310013055c3c3803f0276166c3ad80d7023d001e3b7800582be02643b3873100020584393878f092603d406b80d9030d0006002823f08de0004011854d0115000600b80010016001c066810c800f005c0058007001210fc001815f077a0b5c006800f0006002c0af82d7077a001400b823f000e161c21f852f0775003e05184d504fa2a52006c00300160b5c1de8017000e10fc0ad83ba8017001c0028017047e1614000818d0016058c0a781070202073403281c5020a07a40ee81930369002e002818d047e161c16488790a19001e0048005002e08fc2c38001087e000c05a8007004e03342a3810d0312030c0c688cf0862032c0da8c7f02ba015c085812f0af10026002823f0002005c21f80c5001203ac01d80b5031a0422004c001002e10fc00482c5019a) (ReplayFast.packedGroup 0 0x6800b0f2a057c39880030f26058439380090f12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24527 : (runProg 6 (evenMask 217) (s24527,get4 s24527 0) p24527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h63 h64 h72 h76 h80 h84 h103 h108 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4045 u8 8) u63 63) u72 72) u127 127)
  have u81 := (R (R (R (R Z4046 u8 8) u63 63) u72 72) u127 127)
  have u33 := (R (R (R (R Z4047 u8 8) u63 63) u72 72) u127 127)
  have u97 := (R (R (R (R Z4048 u8 8) u63 63) u72 72) u127 127)
  have u39 := (R (R (R (R (R Z4882 u8 8) u63 63) u72 72) u103 103) u127 127)
  have good : Claims4 f s24527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1155,Z6683,Z1155,Z1155⟩,(R Z2158 u44 44),Z3067⟩,⟨⟨(R u65 Z232 65),(R Z6006 u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,Z6876,Z1355,Z1355⟩,(R u109 Z2361 109),Z3489⟩,⟨⟨Z550,Z6188,Z550,Z550⟩,⟨Z1500,Z7128,Z1500,Z1500⟩,(R Z2654 u20 20),Z3848⟩,⟨⟨Z936,Z6452,Z936,Z936⟩,⟨Z1818,Z7559,Z1818,Z1818⟩,(R (R Z2888 u116 116) u128 128),(R (R (R (R Z4875 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5707 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,Z6726,Z1197,Z1197⟩,(R Z2212 u44 44),(R Z3205 u128 128)⟩,⟨⟨(R Z296 u72 72),Z6050,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1400,Z6918,Z1400,Z1400⟩,(R u49 Z2495 49),Z3546⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z6238,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1535 93),(R Z7242 u116 116),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2764,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u84 Z1017 84),Z6496,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7718 u116 116),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2959,Z5117⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5850,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1238 84),Z6768,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u108 Z2280 108),Z3317⟩,⟨⟨(R u1 Z408 1),Z6094,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1435 u20 20),Z6992,(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u49 Z2527 49),Z3639⟩,⟨⟨(R u80 Z709 80),Z6284,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u64 Z1613 64),(R Z7314 u116 116),(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z2783,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),Z6550,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1972 u104 104),Z7844,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2990,Z5244⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5960,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z6837,Z1327,Z1327⟩,(R u109 Z2323 109),Z3410⟩,⟨⟨Z502,Z6134,Z502,Z502⟩,⟨(R u93 Z1484 93),(R Z7062 u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2579 49),Z3767⟩,⟨⟨(R u80 Z819 80),Z6408,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1751,(R Z7386 u116 116),Z1751,Z1751⟩,Z2841,(R (R Z4843 u8 8) u72 72)⟩,⟨⟨Z1131,Z6594,Z1131,Z1131⟩,(R u40 (R u39 Z2036 39) 40),Z3035,Z5509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5649 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z6694,Z1167,Z1167⟩,(R u108 Z2165 108),(R u108 Z3088 108)⟩,⟨⟨Z247,Z6014,Z247,Z247⟩,⟨Z1359,Z6891,Z1359,Z1359⟩,(R u109 Z2365 109),Z3496⟩,⟨⟨(R Z559 u76 76),Z6198,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1505 29),Z7175,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2714 113),Z3857⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6460,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u40 Z1824 40),(R Z7621 u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u49 Z2895 49),(R (R (R (R Z4893 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5742 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1201,Z6739,Z1201,Z1201⟩,(R u108 Z2220 108),Z3209⟩,⟨⟨Z300,Z6060,Z300,Z300⟩,⟨Z1408,Z6923,Z1408,Z1408⟩,(R u113 Z2506 113),Z3585⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6248,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R Z7251 u116 116),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2771,(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R u84 Z1023 84),(R Z6512 u116 116),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1924,Z7738,Z1924,Z1924⟩,Z2968,Z5132⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5862 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),Z6774,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u108 (R Z2291 u76 76) 108),Z3326⟩,⟨⟨(R u65 Z441 65),Z6106,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1444 84),(R Z7003 u116 116),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2531 49),Z3651⟩,⟨⟨(R Z746 u16 16),Z6354,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1638 80),Z7343,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2787,(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R Z1091 u81 81),Z6558,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1976 u104 104),Z2995,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,Z5968,Z139,Z139⟩,⟨Z1337,Z6845,Z1337,Z1337⟩,(R u109 Z2328 109),Z3437⟩,⟨⟨(R Z507 u76 76),Z6150,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1488 93),Z7084,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2591 49),Z3795⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6416,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1762 u97 97),Z7503,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2847,(R (R Z4849 u8 8) u72 72)⟩,⟨⟨Z1137,(R Z6658 u116 116),Z1137,Z1137⟩,Z2083,Z3049,(R (R Z5531 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5662 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,Z6713,Z1184,Z1184⟩,(R u108 Z2176 108),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z270 u8 8),Z6022,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1369,Z6903,Z1369,Z1369⟩,(R u45 Z2395 45),Z3503⟩,⟨⟨(R Z563 u76 76),Z6214,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1527 93),Z7179,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2734,Z3875⟩,⟨⟨(R u84 Z969 84),Z6476,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1831 40),Z7655,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2928 113),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5751 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6751,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,Z2231,(R u64 Z3278 64)⟩,⟨⟨Z343,Z6068,Z343,Z343⟩,⟨Z1412,Z6950,Z1412,Z1412⟩,(R u113 Z2512 113),Z3614⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6258,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z7280 u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2775,(R (R (R (R Z4783 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1032 84),Z6520,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1943,(R Z7757 u116 116),Z1943,Z1943⟩,Z2976,Z5148⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),Z6797,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2302 45),Z3352⟩,⟨⟨Z455,Z6115,Z455,Z455⟩,⟨Z1452,Z7029,Z1452,Z1452⟩,(R u113 Z2555 113),Z3715⟩,⟨⟨(R u80 Z756 80),Z6368,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1654 u128 128),Z7353,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2820,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨Z1108,(R Z6578 u116 116),Z1108,Z1108⟩,(R u40 (R u39 Z1984 39) 40),Z2999,Z5431⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5982,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1345,Z6853,Z1345,Z1345⟩,(R u45 Z2335 45),Z3454⟩,⟨⟨(R Z511 u76 76),Z6162,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1492 93),Z7090,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2615 113),Z3811⟩,⟨⟨(R Z908 u17 17),Z6432,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1789 u33 33),Z7522,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2853,(R (R Z4859 u8 8) u72 72)⟩,⟨⟨Z1142,(R Z6666 u116 116),Z1142,Z1142⟩,(R u109 Z2121 109),(R u64 Z3053 64),Z5592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5697 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z6718,Z1193,Z1193⟩,Z2187,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z291,Z6034,Z291,Z291⟩,⟨Z1393,Z6908,Z1393,Z1393⟩,Z2435,Z3531⟩,⟨⟨(R u12 Z573 12),Z6222,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1531 93),Z7218,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2755,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z979,Z6484,Z979,Z979⟩,⟨Z1848,Z7695,Z1848,Z1848⟩,Z2942,(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5785 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1229,(R Z6758 u116 116),Z1229,Z1229⟩,(R u108 Z2273 108),(R u64 Z3282 64)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6086,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u12 Z1423 12),Z6983,(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u49 Z2523 49),Z3632⟩,⟨⟨(R Z693 u16 16),Z6274,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1591 93),Z7307,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2779,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1040 84) u116 116),Z6534,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1967,(R Z7785 u116 116),Z1967,Z1967⟩,Z2984,(R (R Z5177 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5942,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z6813,Z1307,Z1307⟩,(R u109 Z2317 109),Z3366⟩,⟨⟨(R u12 Z472 12),Z6124,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1468 29),Z7050,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2575,Z3738⟩,⟨⟨Z776,Z6390,Z776,Z776⟩,⟨(R Z1734 u33 33),Z7367,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z1119,Z6586,Z1119,Z1119⟩,(R u40 (R u39 Z2031 39) 40),Z3028,Z5469⟩⟩,⟨⟨⟨Z218,Z5990,Z218,Z218⟩,⟨Z1350,(R Z6871 u116 116),Z1350,Z1350⟩,(R u109 Z2356 109),Z3462⟩,⟨⟨(R u12 Z522 12),Z6178,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z7116,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2650 u20 20),Z3830⟩,⟨⟨(R u84 Z923 84),Z6440,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7535,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u64 Z2858 64),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨Z1147,Z6678,Z1147,Z1147⟩,Z2136,(R u64 Z3059 64),Z5608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5636,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1158,Z6684,Z1158,Z1158⟩,(R Z2159 u44 44),(R u64 Z3070 64)⟩,⟨⟨(R u65 Z233 65),(R Z6008 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,Z6884,Z1356,Z1356⟩,(R u109 Z2362 109),Z3491⟩,⟨⟨Z554,Z6192,Z554,Z554⟩,⟨(R u29 Z1502 29),Z7135,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2682 49),Z3849⟩,⟨⟨Z953,Z6454,Z953,Z953⟩,⟨(R u40 Z1819 40),Z7588,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R Z2889 u104 104) u116 116),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5723,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1198,Z6729,Z1198,Z1198⟩,(R Z2213 u44 44),(R Z3206 u128 128)⟩,⟨⟨(R Z297 u72 72),Z6052,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1402,Z6919,Z1402,Z1402⟩,(R u49 Z2496 49),Z3547⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6242,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1536 93),Z7245,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2768,(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u84 Z1018 84),Z6498,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1905 109),(R Z7721 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2962,Z5125⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5851 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1240 84),Z6769,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u108 Z2282 108),Z3319⟩,⟨⟨Z429,Z6096,Z429,Z429⟩,⟨Z1440,Z6997,Z1440,Z1440⟩,(R u49 Z2528 49),Z3641⟩,⟨⟨Z715,Z6286,Z715,Z715⟩,⟨(R u64 Z1619 64),Z7318,(R u64 Z1619 64),(R u64 Z1619 64)⟩,Z2784,(R (R Z4816 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),Z6552,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1973 u104 104),Z7846,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2991,Z5254⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5962,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1330,Z6839,Z1330,Z1330⟩,(R u109 Z2324 109),Z3432⟩,⟨⟨Z504,Z6136,Z504,Z504⟩,⟨(R u93 Z1485 93),Z7066,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2588 49),Z3774⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6410,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1759 u97 97),Z7390,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2844,(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z1133,Z6596,Z1133,Z1133⟩,(R u40 (R u39 Z2038 39) 40),(R Z3046 u127 127),Z5521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5651 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,Z6696,Z1172,Z1172⟩,(R u108 Z2166 108),(R u108 Z3094 108)⟩,⟨⟨Z255,Z6016,Z255,Z255⟩,⟨Z1360,(R Z6895 u116 116),Z1360,Z1360⟩,(R u45 (R u39 Z2384 39) 45),Z3498⟩,⟨⟨(R Z560 u76 76),Z6200,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1506 29),Z7176,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2719 113),Z3861⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6470 u116 116),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u40 Z1825 40),Z7625,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2916,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5748,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1203,(R Z6742 u116 116),Z1203,Z1203⟩,(R u108 Z2223 108),(R u64 Z3275 64)⟩,⟨⟨(R u39 Z320 39),Z6062,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1409,(R Z6926 u116 116),Z1409,Z1409⟩,(R u113 Z2507 113),Z3589⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6252,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),(R Z7259 u116 116),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2772,(R (R Z4772 u8 8) u72 72)⟩,⟨⟨(R u84 Z1026 84),Z6514,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u40 Z1936 40),Z7739,(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2970,(R (R Z5137 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5870 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1281 93),Z6775,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u108 (R Z2292 u76 76) 108),Z3328⟩,⟨⟨(R u65 Z446 65),Z6108,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1446,Z7004,Z1446,Z1446⟩,(R u49 Z2532 49),Z3691⟩,⟨⟨(R Z747 u16 16),Z6358,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1640 80),Z7344,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u39 Z2797 39),(R (R (R (R Z4825 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1095,Z6560,Z1095,Z1095⟩,(R u40 (R u39 Z1978 39) 40),Z2996,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5974,Z141,Z141⟩,⟨Z1341,Z6846,Z1341,Z1341⟩,(R u45 Z2330 45),Z3439⟩,⟨⟨(R Z508 u76 76),Z6154,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1489 93),Z7085,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2612 113),Z3797⟩,⟨⟨Z883,(R Z6426 u116 116),Z883,Z883⟩,⟨(R Z1763 u97 97),(R Z7506 u116 116),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u40 Z2850 40),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1138,(R Z6660 u116 116),Z1138,Z1138⟩,(R u45 Z2084 45),(R Z3050 u127 127),(R (R Z5541 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5671 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1190,Z6714,Z1190,Z1190⟩,(R u108 Z2177 108),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z281,Z6024,Z281,Z281⟩,⟨Z1370,Z6904,Z1370,Z1370⟩,(R u45 (R u39 Z2397 39) 45),Z3505⟩,⟨⟨Z564,Z6216,Z564,Z564⟩,⟨(R u93 Z1528 93),(R Z7182 u116 116),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2742,Z3879⟩,⟨⟨(R u84 Z970 84),Z6478,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1834,Z7680,Z1834,Z1834⟩,(R u113 Z2933 113),(R (R (R (R Z4902 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5752 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6753,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,Z2235,(R u64 Z3279 64)⟩,⟨⟨(R Z347 u72 72),(R Z6078 u116 116),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1413,Z6960,Z1413,Z1413⟩,(R u113 Z2515 113),Z3615⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6260,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),(R Z7281 u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2776,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1037 84) u116 116),Z6524,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1956,Z7761,Z1956,Z1956⟩,Z2978,Z5150⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),Z6801,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2312 45),Z3353⟩,⟨⟨Z459,Z6118,Z459,Z459⟩,⟨(R u84 Z1454 84),Z7037,(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u113 Z2556 113),Z3716⟩,⟨⟨(R u80 Z757 80),(R Z6378 u116 116),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1712,(R Z7356 u116 116),Z1712,Z1712⟩,(R (R Z2834 u103 103) u127 127),(R (R Z4829 u8 8) u72 72)⟩,⟨⟨Z1111,(R Z6580 u116 116),Z1111,Z1111⟩,(R u40 (R u39 Z1987 39) 40),Z3009,Z5434⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5984,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1347,Z6854,Z1347,Z1347⟩,(R u45 Z2336 45),Z3455⟩,⟨⟨Z512,Z6164,Z512,Z512⟩,⟨(R u93 Z1493 93),Z7091,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2616 113),Z3813⟩,⟨⟨(R u84 Z920 84),Z6434,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1800,(R Z7525 u116 116),Z1800,Z1800⟩,(R u64 (R u40 Z2854 40) 64),(R (R Z4861 u8 8) u72 72)⟩,⟨⟨Z1143,(R Z6668 u116 116),Z1143,Z1143⟩,(R u109 Z2122 109),Z3054,Z5595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5704 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1194,Z6720,Z1194,Z1194⟩,Z2189,(R u64 Z3169 64)⟩,⟨⟨Z293,Z6038,Z293,Z293⟩,⟨Z1394,(R Z6911 u116 116),Z1394,Z1394⟩,(R u108 (R u80 Z2468 80) 108),Z3540⟩,⟨⟨(R u12 Z579 12),Z6224,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1532 93),Z7229,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2757,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z980,Z6486,Z980,Z980⟩,⟨(R u108 Z1853 108),(R Z7699 u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2946,(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5787 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1231,Z6762,Z1231,Z1231⟩,(R u108 Z2274 108),(R u64 Z3283 64)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z6088,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u12 Z1425 12),(R Z6986 u116 116),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u49 Z2524 49),Z3633⟩,⟨⟨(R Z694 u16 16),Z6276,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),Z7309,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2780,(R (R (R (R Z4812 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R (R u84 Z1041 84) u116 116),Z6536,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1968,Z7789,Z1968,Z1968⟩,Z2985,(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5954,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1321,Z6829,Z1321,Z1321⟩,(R u109 Z2320 109),Z3373⟩,⟨⟨(R u12 Z475 12),Z6128,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1473 29),Z7054,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2576 49),Z3741⟩,⟨⟨(R u80 Z806 80),Z6394,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1735 u33 33),Z7368,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R (R Z2838 u103 103) u127 127),(R (R (R (R Z4837 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1124,Z6588,Z1124,Z1124⟩,(R u40 (R u39 Z2032 39) 40),Z3029,Z5474⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5992,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,(R Z6872 u116 116),Z1351,Z1351⟩,(R u109 Z2357 109),Z3463⟩,⟨⟨Z524,Z6182,Z524,Z524⟩,⟨(R u93 Z1497 93),Z7119,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2651 u20 20),Z3837⟩,⟨⟨(R u84 Z924 84),Z6442,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7536,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u40 Z2859 40),(R (R Z4865 u8 8) u72 72)⟩,⟨⟨Z1148,Z6680,Z1148,Z1148⟩,Z2145,Z3061,Z5610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5637 u63 63) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1160,Z6690,Z1160,Z1160⟩,(R Z2162 u44 44),(R u108 Z3081 108)⟩,⟨⟨(R u65 Z239 65),Z6010,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1357,Z6887,Z1357,Z1357⟩,(R u109 Z2363 109),Z3493⟩,⟨⟨Z555,Z6194,Z555,Z555⟩,⟨(R u29 Z1503 29),(R Z7161 u116 116),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2708 113),Z3854⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6456,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1821,(R Z7599 u116 116),Z1821,Z1821⟩,(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1199,Z6732,Z1199,Z1199⟩,(R Z2214 u44 44),(R Z3207 u128 128)⟩,⟨⟨Z298,Z6054,Z298,Z298⟩,⟨Z1406,Z6921,Z1406,Z1406⟩,(R u49 Z2499 49),Z3551⟩,⟨⟨Z618,Z6244,Z618,Z618⟩,⟨(R u29 Z1554 29),Z7246,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2769,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u84 Z1020 84),Z6500,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u109 Z1906 109),Z7725,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2965,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5852 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1245 84),Z6770,(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u108 Z2285 108),Z3320⟩,⟨⟨(R u65 Z434 65),Z6102,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),Z6998,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2529 49),Z3642⟩,⟨⟨Z722,Z6288,Z722,Z722⟩,⟨(R u64 Z1624 64),Z7323,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2785,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),Z6554,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z1974 u104 104),Z2993,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5964,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1335,(R Z6842 u116 116),Z1335,Z1335⟩,(R u109 Z2325 109),Z3433⟩,⟨⟨Z505,(R Z6146 u116 116),Z505,Z505⟩,⟨(R u93 Z1486 93),Z7082,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2589 49),Z3793⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6412,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1760 u97 97),Z7492,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u64 Z2845 64),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1134,(R Z6654 u116 116),Z1134,Z1134⟩,(R u40 Z2042 40),(R Z3047 u127 127),Z5522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5652 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,Z6702,Z1180,Z1180⟩,(R u108 Z2174 108),(R (R Z3100 u116 116) u128 128)⟩,⟨⟨Z267,Z6018,Z267,Z267⟩,⟨Z1362,Z6899,Z1362,Z1362⟩,(R u45 Z2386 45),Z3500⟩,⟨⟨(R Z561 u76 76),(R Z6210 u116 116),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1508 29),Z7177,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2720 113),Z3866⟩,⟨⟨(R u84 Z967 84),(R Z6472 u116 116),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1828,Z7643,Z1828,Z1828⟩,(R u113 Z2921 113),(R (R (R (R Z4897 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5749 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1205,Z6743,Z1205,Z1205⟩,(R u108 Z2224 108),(R u64 Z3276 64)⟩,⟨⟨(R Z321 u8 8),Z6064,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1410,Z6930,Z1410,Z1410⟩,(R u113 Z2508 113),Z3594⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6254,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z7262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2773,(R (R Z4774 u8 8) u72 72)⟩,⟨⟨(R u84 Z1027 84),Z6516,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u40 Z1937 40),(R Z7754 u116 116),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2972,Z5141⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5871 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),Z6776,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u108 (R Z2293 u76 76) 108),Z3333⟩,⟨⟨(R u65 Z447 65),Z6113,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1448 84),(R Z7022 u116 116),(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u113 Z2553 113),Z3696⟩,⟨⟨(R Z748 u16 16),Z6362,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1644 80),(R Z7347 u116 116),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u39 Z2803 39),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z1101,Z6562,Z1101,Z1101⟩,(R u40 (R u39 Z1982 39) 40),Z2997,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5978,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1342,(R Z6850 u116 116),Z1342,Z1342⟩,(R u45 Z2333 45),Z3451⟩,⟨⟨(R Z509 u76 76),Z6156,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),Z7086,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2613 113),Z3799⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R Z6428 u116 116),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1765,Z7513,Z1765,Z1765⟩,(R u64 Z2851 64),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z1139,(R Z6662 u116 116),Z1139,Z1139⟩,(R u45 Z2095 45),(R Z3051 u127 127),Z5587⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5692 u63 63) u127 127),Z35,Z35⟩,⟨Z1191,Z6715,Z1191,Z1191⟩,(R u108 Z2178 108),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z282,Z6030,Z282,Z282⟩,⟨Z1380,Z6906,Z1380,Z1380⟩,(R u109 Z2409 109),Z3506⟩,⟨⟨(R u12 Z567 12),Z6218,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1529 93),Z7206,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2743,Z3881⟩,⟨⟨(R u84 Z971 84),Z6480,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1837 40),Z7688,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u113 Z2934 113),(R (R (R (R Z4903 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6754,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,Z2241,(R u64 Z3280 64)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z6080 u116 116),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u12 Z1416 12),Z6973,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3617⟩,⟨⟨Z671,(R Z6270 u116 116),Z671,Z671⟩,⟨(R u93 Z1582 93),Z7285,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2777,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1038 84) u116 116),Z6526,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1957,(R Z7782 u116 116),Z1957,Z1957⟩,Z2979,(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5907,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),Z6808,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2315 109),Z3357⟩,⟨⟨Z466,Z6120,Z466,Z466⟩,⟨(R u84 Z1457 84),Z7039,(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u113 Z2557 113),Z3719⟩,⟨⟨(R u80 Z758 80),Z6382,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1723,Z7360,Z1723,Z1723⟩,(R Z2835 u127 127),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z1112,Z6582,Z1112,Z1112⟩,(R u39 Z1989 39),(R Z3021 u63 63),Z5451⟩⟩,⟨⟨⟨Z194,Z5986,Z194,Z194⟩,⟨Z1348,(R Z6869 u116 116),Z1348,Z1348⟩,(R u45 Z2338 45),Z3458⟩,⟨⟨(R u12 Z518 12),Z6170,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1494 93),Z7092,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2617 113),Z3816⟩,⟨⟨(R u84 Z921 84),Z6436,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1801,(R Z7533 u116 116),Z1801,Z1801⟩,(R u40 Z2856 40),(R (R Z4862 u8 8) u72 72)⟩,⟨⟨Z1144,Z6674,Z1144,Z1144⟩,(R u109 Z2128 109),Z3056,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5705,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1195,Z6722,Z1195,Z1195⟩,Z2209,Z3183⟩,⟨⟨(R Z294 u72 72),Z6040,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1395,Z6912,Z1395,Z1395⟩,(R u108 (R u80 Z2474 80) 108),Z3542⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z6226,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1533 93),Z7238,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2762,(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R Z988 u81 81),Z6488,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u108 Z1859 108),Z7701,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2953,Z5115⟩⟩,⟨⟨⟨Z87,(R (R Z5813 u63 63) u127 127),Z87,Z87⟩,⟨(R u84 Z1232 84),Z6765,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u108 Z2276 108),(R u64 Z3284 64)⟩,⟨⟨(R Z352 u103 103),Z6090,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u12 Z1429 12),Z6989,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u49 Z2525 49),Z3635⟩,⟨⟨(R Z695 u16 16),Z6278,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1604 u127 127),Z7310,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2781,(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),(R Z6546 u116 116),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,(R Z7835 u116 116),Z1969,Z1969⟩,Z2987,(R (R Z5191 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5956,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1322,Z6830,Z1322,Z1322⟩,(R u109 Z2321 109),Z3375⟩,⟨⟨Z478,Z6130,Z478,Z478⟩,⟨(R u29 Z1474 29),Z7055,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2577 49),Z3756⟩,⟨⟨(R u80 Z807 80),Z6402,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1736 u33 33),(R Z7383 u116 116),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨Z1127,Z6590,Z1127,Z1127⟩,(R u40 (R u39 Z2033 39) 40),Z3033,Z5479⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5994,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,Z6874,Z1353,Z1353⟩,(R u109 Z2358 109),Z3465⟩,⟨⟨Z528,Z6184,Z528,Z528⟩,⟨(R u93 Z1498 93),Z7124,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2652 u20 20),Z3843⟩,⟨⟨(R u84 Z925 84),Z6444,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1815 u97 97),(R Z7552 u116 116),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2870,(R (R (R (R Z4867 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1149,Z6681,Z1149,Z1149⟩,Z2154,(R u64 Z3063 64),Z5618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5648,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1165,Z6692,Z1165,Z1165⟩,(R u108 Z2164 108),Z3082⟩,⟨⟨Z244,Z6012,Z244,Z244⟩,⟨Z1358,Z6890,Z1358,Z1358⟩,(R u109 Z2364 109),Z3495⟩,⟨⟨Z557,Z6196,Z557,Z557⟩,⟨(R u29 Z1504 29),Z7165,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2713 113),Z3855⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6458,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1822,(R Z7618 u116 116),Z1822,Z1822⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R (R Z4888 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5737 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,Z6738,Z1200,Z1200⟩,(R u108 Z2217 108),(R Z3208 u128 128)⟩,⟨⟨(R Z299 u72 72),Z6058,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1407,Z6922,Z1407,Z1407⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3569⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6246,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z7248,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2770,(R (R (R (R Z4767 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨(R u84 Z1021 84),(R Z6510 u116 116),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7735 u116 116),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2967,Z5131⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5859 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1251 u72 72),(R Z6773 u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u108 (R Z2290 u76 76) 108),Z3325⟩,⟨⟨(R u65 Z440 65),Z6104,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1443,Z6999,Z1443,Z1443⟩,(R u49 Z2530 49),Z3649⟩,⟨⟨Z724,Z6350,Z724,Z724⟩,⟨(R Z1627 u16 16),Z7341,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2786,(R (R Z4820 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),Z6556,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1975,Z2994,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5966,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1336,Z6843,Z1336,Z1336⟩,(R u109 Z2326 109),Z3434⟩,⟨⟨(R Z506 u76 76),(R Z6148 u116 116),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1487 93),Z7083,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2590 49),Z3794⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6414,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1761 u97 97),(R Z7495 u116 116),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u40 Z2846 40),(R (R (R (R Z4848 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1135,(R Z6656 u116 116),Z1135,Z1135⟩,(R u40 (R Z2056 u8 8) 40),(R Z3048 u127 127),Z5529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,Z6704,Z1181,Z1181⟩,(R u108 Z2175 108),Z3105⟩,⟨⟨(R Z269 u8 8),Z6020,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1368,Z6901,Z1368,Z1368⟩,(R u45 (R u39 Z2393 39) 45),Z3501⟩,⟨⟨(R Z562 u76 76),(R Z6212 u116 116),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1510 29),Z7178,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2726 113),Z3868⟩,⟨⟨(R u84 Z968 84),Z6474,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u40 Z1830 40),(R Z7646 u116 116),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u113 Z2927 113),(R (R (R (R Z4900 u8 8) u63 63) u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,Z6748,Z1210,Z1210⟩,(R u108 Z2225 108),(R u64 Z3277 64)⟩,⟨⟨Z340,Z6066,Z340,Z340⟩,⟨Z1411,Z6946,Z1411,Z1411⟩,(R u113 Z2511 113),Z3613⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6256,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R Z7278 u116 116),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2774,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u84 Z1029 84),Z6518,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u40 Z1940 40),(R Z7756 u116 116),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2973,(R (R Z5147 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5872 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),Z6777,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u108 (R Z2294 u76 76) 108),Z3351⟩,⟨⟨(R u65 Z452 65),Z6114,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1450 84),(R Z7025 u116 116),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2554 113),Z3710⟩,⟨⟨(R u80 Z755 80),Z6366,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1649 80),Z7351,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2817,(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z1107,Z6564,Z1107,Z1107⟩,(R u40 (R u39 Z1983 39) 40),Z2998,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5980,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1344,Z6851,Z1344,Z1344⟩,(R u45 Z2334 45),Z3452⟩,⟨⟨Z510,Z6158,Z510,Z510⟩,⟨(R u93 Z1491 93),(R Z7089 u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2614 113),Z3800⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6430,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u39 Z1770 39),(R Z7516 u116 116),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u40 Z2852 40),(R (R (R (R Z4858 u8 8) u63 63) u72 72) u127 127)⟩,⟨⟨Z1140,(R Z6664 u116 116),Z1140,Z1140⟩,(R u109 Z2115 109),Z3052,Z5589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1192,Z6717,Z1192,Z1192⟩,Z2182,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z290,Z6032,Z290,Z290⟩,⟨Z1389,Z6907,Z1389,Z1389⟩,(R u109 Z2412 109),Z3527⟩,⟨⟨(R u12 Z568 12),Z6220,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1530 93),(R Z7209 u116 116),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2750,Z3889⟩,⟨⟨(R u84 Z972 84),Z6482,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u108 Z1846 108),(R Z7691 u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u113 Z2939 113),Z5093⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5773 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1228 84),Z6755,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u108 Z2269 108),(R u64 Z3281 64)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6082,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u12 Z1419 12),Z6982,(R u12 Z1419 12),(R u12 Z1419 12)⟩,Z2522,Z3620⟩,⟨⟨(R Z692 u16 16),(R Z6272 u116 116),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1590 93),Z7290,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2778,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z6528,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1960,(R Z7784 u116 116),Z1960,Z1960⟩,Z2983,Z5176⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5935,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1304 u81 81),Z6809,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2316 109),Z3359⟩,⟨⟨(R u12 Z471 12),Z6122,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1462 u76 76),(R Z7047 u116 116),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u113 Z2558 113),Z3737⟩,⟨⟨(R u80 Z759 80),Z6386,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1733 u33 33),(R Z7364 u116 116),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R Z2836 u103 103),(R (R Z4835 u8 8) u72 72)⟩,⟨⟨Z1114,Z6584,Z1114,Z1114⟩,(R u39 Z1996 39),Z3023,Z5462⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5988,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,(R Z6870 u116 116),Z1349,Z1349⟩,(R u45 Z2339 45),Z3460⟩,⟨⟨(R u12 Z519 12),Z6172,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1495 93),Z7093,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2626 u116 116),Z3823⟩,⟨⟨(R u84 Z922 84),Z6438,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7534,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u64 (R u40 Z2857 40) 64),(R (R Z4863 u8 8) u72 72)⟩,⟨⟨Z1145,Z6676,Z1145,Z1145⟩,(R Z2133 u97 97),(R u64 Z3057 64),Z5605⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5706 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,(R Z6725 u116 116),Z1196,Z1196⟩,(R Z2211 u44 44),Z3202⟩,⟨⟨(R Z295 u72 72),Z6046,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1396,Z6914,Z1396,Z1396⟩,(R u49 Z2490 49),Z3545⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6228,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1534 93),Z7239,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2763,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u84 Z1016 84),Z6494,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7703,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2958,Z5116⟩⟩,⟨⟨⟨Z88,Z5814,Z88,Z88⟩,⟨(R u84 Z1234 84),Z6766,(R u84 Z1234 84),(R u84 Z1234 84)⟩,(R u108 Z2279 108),(R u64 (R Z3285 u63 63) 64)⟩,⟨⟨Z406,Z6092,Z406,Z406⟩,⟨(R u12 Z1432 12),Z6990,(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u49 Z2526 49),Z3637⟩,⟨⟨(R u80 Z708 80),Z6280,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1606,Z7311,Z1606,Z1606⟩,Z2782,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),(R Z6548 u116 116),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1971 u104 104),(R Z7840 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2988,(R (R Z5192 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5958,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,(R Z6833 u116 116),Z1323,Z1323⟩,(R u109 Z2322 109),Z3382⟩,⟨⟨Z491,Z6132,Z491,Z491⟩,⟨(R u29 Z1483 29),Z7057,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2578 49),Z3763⟩,⟨⟨(R u80 Z813 80),Z6404,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1737 u33 33),(R Z7385 u116 116),(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2840,(R (R Z4839 u8 8) u72 72)⟩,⟨⟨Z1128,Z6592,Z1128,Z1128⟩,(R u40 (R u39 Z2035 39) 40),Z3034,(R (R Z5507 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5996,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,Z6875,Z1354,Z1354⟩,(R u109 Z2359 109),Z3488⟩,⟨⟨Z531,Z6186,Z531,Z531⟩,⟨(R u93 Z1499 93),Z7126,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R Z2653 u20 20),Z3847⟩,⟨⟨(R Z934 u81 81),Z6450,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7554 u116 116),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R Z4873 u8 8) u72 72)⟩,⟨⟨Z1154,Z6682,Z1154,Z1154⟩,Z2156,(R u64 Z3065 64),(R (R Z5624 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24527 ok24527)
