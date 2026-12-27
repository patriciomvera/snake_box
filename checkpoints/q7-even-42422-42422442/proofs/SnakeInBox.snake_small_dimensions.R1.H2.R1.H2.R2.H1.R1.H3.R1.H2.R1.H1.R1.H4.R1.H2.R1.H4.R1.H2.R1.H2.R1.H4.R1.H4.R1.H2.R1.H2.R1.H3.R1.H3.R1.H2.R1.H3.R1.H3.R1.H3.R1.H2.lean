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
private def s34063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 891794097059708948) (lf 57349)) (node (lf 12416491657) (lf 8855301932278463594524) (lf 12416491657) (lf 12416491657)) (node (lf 1630403) (lf 1116998268757852224) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1130534360702631992) (lf 7047274535) (lf 7047274535))) (node (node (lf 598025) (lf 3416479) (lf 8707755005684329529380) (lf 598025)) (node (lf 7010555477762724118670) (lf 900806792127774750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 16912449614) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 7231790284410349322248) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161436819) (lf 963869287243235380) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 9150548925446248644652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 747682759690207244) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 6789068428839538032652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 9150503893848021368884) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 792718756635082774) (lf 16980386013) (lf 16980386013)) (node (lf 1729450434685173856) (lf 6125057700878335901710) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 1335443) (lf 3342661) (lf 7305649325995941199894) (lf 1335443)) (node (lf 26941055131685) (lf 1134992876326469660) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 136352327729216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004680) (lf 108862053875782) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5167620109) (lf 954848888547205148) (lf 828759095439196208) (lf 5167620109)) (node (lf 11879702701) (lf 8265105202209998159902) (lf 11879702701) (lf 11879702701)) (node (lf 6510207053) (lf 138552827412566) (lf 6510207053) (lf 6510207053)) (node (lf 925801) (lf 7231862342004387381256) (lf 925801) (lf 925801))) (node (node (lf 954862087519248516) (lf 107215269249088) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107957911) (lf 7379517380278345973806) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101255893) (lf 1130537656284774412) (lf 15101255893) (lf 15101255893)) (node (lf 1117028513516142806) (lf 9076473701182937939980) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 15033680028) (lf 1117024659922944112) (lf 15033680028) (lf 15033680028)) (node (lf 4362575901) (lf 131953475846196) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 1107967979960582166) (lf 15101321375) (lf 15101321375)) (node (lf 3457297) (lf 792711606722494478) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 7305793441184017317910) (lf 13221568645)) (node (lf 130303739125901) (lf 138548935098396) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 136352864600136) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 1108015258624950299) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3154370575) (lf 878307491057238046) (lf 1062950674377801784) (lf 3154370575)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473472877428808) (lf 698136016694919176) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 16443662515) (lf 9002839845076273135624) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419851410) (lf 918844288233209928) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953558581) (lf 1135002771931119662) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 891797947900542990) (lf 761939) (lf 761939)) (node (lf 8121032761) (lf 7231952416195958210572) (lf 8121032761) (lf 8121032761))) (node (node (lf 12148121765) (lf 7895918118056491204636) (lf 12148121765) (lf 12148121765)) (node (lf 16980091053) (lf 1008906378532208694) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 882796796832153638) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 1098956382189453326) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 747687705076613156) (lf 2617434119)) (node (lf 26941189316623) (lf 9150395795362336374814) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 136353133035596) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 9002641686692668473352) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122893) (lf 1008900885470511148) (lf 1107994367903989830) (lf 122893)) (node (lf 93091568025198314593222676) (lf 9150449846254446313516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544200348022960848916) (lf 85221278810120) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028083) (lf 9003074032256896827400) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1286299) (lf 13691805772) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 9150404814656219037748) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 1130500273425743892) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 5534689832924518449166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503581351) (lf 7379508363183486566428) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1130512369932877872) (lf 7852630117) (lf 7852630117)) (node (lf 3457325) (lf 9002749779680795328532) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 9076689878363098628116) (lf 1106053)) (node (lf 101166211170440) (lf 7527172387765978988572) (lf 101166211170440) (lf 101166211170440)) (node (lf 46734412161093) (lf 9150539929242110165056) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1107986673805738040) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3539325) (lf 6789194543922755797030) (lf 1138699)) (node (lf 8781505959783715618958) (lf 7896125284738862252062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990904631520952460) (lf 9298167936022699835476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 6051207670890045292552) (lf 1974385) (lf 1974385))) (node (node (lf 5704491029) (lf 12080930868) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424645268) (lf 9298167914032467279916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 828739301008433164) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9298276040562678857908) (lf 8707529812508821061644) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777399822) (lf 1135024764781297750) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 1135006070466002996) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 1130504671606538262) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 7305649321597894688782) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3342663) (lf 7305658333195195957270) (lf 872488965)) (node (lf 59926672416781) (lf 8855392004271011168284) (lf 59926672416781) (lf 59926672416781)) (node (lf 98531217821735768226848834) (lf 963880277192065096) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 1071965573368102982) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093899) (lf 1116982328255512604) (lf 882802290967740464) (lf 112710479093899)) (node (lf 16174686383) (lf 9150593953745941037086) (lf 16174686383) (lf 16174686383)) (node (lf 7583948873) (lf 9298276029010826690656) (lf 7583948873) (lf 7583948873)) (node (lf 16175186156) (lf 7231871349203642138632) (lf 16175186156) (lf 16175186156))) (node (node (lf 3691241495) (lf 963875879145463872) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950551) (lf 738668406630473742) (lf 16711950551) (lf 16711950551)) (node (lf 1117028512710705334) (lf 7231862344203410636812) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 864791189248278582) (lf 8389107765) (lf 8389107765)) (node (lf 1843421) (lf 1130500274499485732) (lf 1843421) (lf 1843421)) (node (lf 3408153) (lf 7305739393590442262542) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 9002902903167637831702) (lf 11074183301)) (node (lf 130304007577741) (lf 8264916051025648255006) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 13690847308) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873101) (lf 1130538762775740532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25840603750407) (lf 1134996726899245086) (lf 9076861034940148318264) (lf 25840603750407)) (node (lf 16308920467) (lf 98967589650476) (lf 16308920467) (lf 16308920467)) (node (lf 7718232147) (lf 698140414741495816) (lf 7718232147) (lf 7718232147)) (node (lf 9224480056519836713138) (lf 8707745983091911983112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675913) (lf 963880282359513160) (lf 1543675913) (lf 1543675913)) (node (lf 66524816023607) (lf 117659421818926) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 1062934733740933134) (lf 680011) (lf 680011)) (node (lf 16712114361) (lf 9002839847275296391180) (lf 16712114361) (lf 16712114361))) (node (node (lf 15369412773) (lf 6715389547731715719196) (lf 15369412773) (lf 15369412773)) (node (lf 4362592303) (lf 8265096208204882935862) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 137999850209318) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 9076897040647423164430) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 792723701350400036) (lf 10134560903)) (node (lf 91276186993368266130636814) (lf 7379517371482252951582) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5167996997) (lf 14227767374) (lf 5167996997) (lf 5167996997)) (node (lf 9298240007368016167084) (lf 6493893499862860808200) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288440841) (lf 11543273516) (lf 1108015258624950376) (lf 3288440841)) (node (lf 134702322573477) (lf 109962706092076) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509764628) (lf 1071941932593037320) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104664576181) (lf 5534662810227242549260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286173) (lf 136350381572174) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780468) (lf 864790089736650804) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321749) (lf 1130511268542185492) (lf 6510321749) (lf 6510321749)) (node (lf 1139548160517701820) (lf 7231790287708884205582) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100617059360903) (lf 8264952078723155656732) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 138550679928886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 1130533260654116912) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 6789194534027151147028) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 9076861015148939018260) (lf 1597573)) (node (lf 3154485291) (lf 918820091125661724) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 8855446067257749012544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 107762542248004) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 774708756574732316) (lf 7305793449980110340134) (lf 13624254603)) (node (lf 3288719405) (lf 963857187447881758) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097415308) (lf 131955623329876) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913457) (lf 7305586267904576503816) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626131) (lf 963870386754863158) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038151) (lf 882790748511567884) (lf 14967038151) (lf 14967038151)) (node (lf 113038991888536552793096246) (lf 6051207673089068548108) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12819095695) (lf 14362894422) (lf 12819095695) (lf 12819095695)) (node (lf 2056371) (lf 9150539922645040398388) (lf 2056371) (lf 2056371)) (node (lf 9298167940976408625308) (lf 85222218334230) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3350935) (lf 9002749776382260445198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 792716004769005590) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 8855401011470265925660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127007083520135) (lf 8265096218100487585864) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943787) (lf 129752774836328) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 10940022812) (lf 9076861030542101807152) (lf 774704907278172292)) (node (lf 132504104607917) (lf 131951999451166) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510190665) (lf 136355548954736) (lf 6510190665) (lf 6510190665)) (node (lf 16175186096) (lf 6789194527430081380360) (lf 16175186096) (lf 16175186096))) (node (node (lf 100615985488019) (lf 1080969474624847936) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 9150449847353957941294) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711852233) (lf 1130494775464869902) (lf 16711852233) (lf 16711852233)) (node (lf 66528440393833) (lf 7231871351402665394188) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 900819986267308086) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 1130512369127571492) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 9002839848374808018958) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1107967979624923158) (lf 1105927)) (node (lf 6936768500368374268044) (lf 7084333437505344225310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047028745) (lf 8855401037858544992332) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 6051162634893771505672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206178758790) (lf 13087522846) (lf 9002902928456405270596) (lf 783713206178758790)) (node (lf 29140480991253) (lf 8264961094718503436332) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 8707754990291166740488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261038683465875464) (lf 954875282128011340) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8120639541) (lf 123156980039726) (lf 8120639541) (lf 8120639541)) (node (lf 1810635) (lf 1107970730014720014) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 9002893890470824935436) (lf 1007731) (lf 1007731))) (node (node (lf 8412526040113556504708) (lf 7895981168451274506268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 8265105215404137693238) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1130534359494672422) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7305586274501646270484) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 7231952429390097743908) (lf 11208351879)) (node (lf 131403519221927) (lf 8264961087021922041886) (lf 131403519221927) (lf 131403519221927)) (node (lf 5167947789) (lf 14362001486) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007367613317292) (lf 639585920856735752) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1225005487863463944) (lf 1008901984982138926) (lf 9076870070726705397868) (lf 1225005487863463944)) (node (lf 101716973625493) (lf 9298077842039919706156) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 1107970729612066824) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028021) (lf 7231763265011608305676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020038606860) (lf 639043) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516147) (lf 9298023803242437673012) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1130533258775068692) (lf 6241820749) (lf 6241820749)) (node (lf 8389599297) (lf 6124994650483552600078) (lf 8389599297) (lf 8389599297))) (node (node (lf 11879637157) (lf 7527091322972686172188) (lf 11879637157) (lf 11879637157)) (node (lf 12953559217) (lf 9150485886046581620800) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 1107982275759226928) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 7231952420594004721684) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 6125057705276382412822) (lf 1597575)) (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 9150666030031676768320) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 1071964473856475204) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 1107976775717945382) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 1134993975838097438) (lf 4362477613) (lf 4362477613)) (node (lf 5302181903) (lf 8855446079352376918102) (lf 5302181903) (lf 5302181903)) (node (lf 7584194665) (lf 9002686722688942260232) (lf 7584194665) (lf 7584194665))) (node (node (lf 810733704834072708) (lf 12215148598) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 8264952088618760306734) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 85221547245580) (lf 16577650839) (lf 16577650839)) (node (lf 136905775440087) (lf 7231799293808627335180) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15100797085) (lf 1135030259721961539) (lf 15100797085) (lf 15100797085)) (node (lf 9224227824150015983770) (lf 9150593965840568942644) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054863) (lf 1130534358420930582) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 747675610448707598) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 828744801788035094) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 123155772080156) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 117661166649416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478765) (lf 135250333057128) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980775231620) (lf 783715955963707422) (lf 9076680890955053170744) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 8264925065921484406828) (lf 3691421747) (lf 3691421747)) (node (lf 925773) (lf 137998641618964) (lf 925773) (lf 925773)) (node (lf 7986896947) (lf 7231952413996934955016) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171532423) (lf 1135014321366990912) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 8265060175009817395246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136353804878024) (lf 828747553117241358) (lf 136353804878024) (lf 136353804878024)) (node (lf 66528440295481) (lf 7305703363693911605260) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10773348927599370608674) (lf 6346391615862070296604) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058221) (lf 7896125297933001785398) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 792724804284579878) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 9076680867865308987406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 6494001601647080685604) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 95668115193886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490495625) (lf 9298167931624653324364) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091597) (lf 7231754255613330292744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95668115988614) (lf 918841537910636588) (lf 1107993268392362052) (lf 95668115988614)) (node (lf 64324987297813) (lf 864785691690139692) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 882790748243132424) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 1071931485487693832) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 153935386148872) (lf 1080976071694614604) (lf 153935386148872) (lf 153935386148872)) (node (lf 136901614297269) (lf 7084369478396991160372) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 1130493676355878932) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 1098955282677825548) (lf 2072701) (lf 2072701))) (node (node (lf 10847144907794593103878) (lf 9150368772665060474908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292335) (lf 117659958689846) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130504673351368752) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 9076626836764408348708) (lf 13356032135)) (node (lf 105015105872015) (lf 100066161770526) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 1135039055815114830) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 5534689829625983565832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 8265096202707324796972) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295802005) (lf 666609718919331852) (lf 14295802005) (lf 14295802005)) (node (lf 139104664461525) (lf 5534689831825006821388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345237) (lf 1080980469741125716) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558540946620442) (lf 8265042163909842763828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 738675561106538518) (lf 6241755165) (lf 6241755165)) (node (lf 8121098337) (lf 7305586271203111387150) (lf 8121098337) (lf 8121098337))) (node (node (lf 11879637129) (lf 9297978754052024352796) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 138001058168888) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 9076626827968315326484) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 8707754996888236507156) (lf 286725)) (node (lf 12416589961) (lf 9150449837458353291292) (lf 12416589961) (lf 12416589961)) (node (lf 1663171) (lf 1135012667535769664) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 1098979471933243419) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 3441021) (lf 9002902910864219226148) (lf 13490004103)) (node (lf 8781505959783715651750) (lf 7896107270340352737310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 8855401042256591503444) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268718) (lf 7305577260705321746440) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7748434236364146507923) (lf 1008905283517022260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 117659287601196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618382004) (lf 7231790286609372577804) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551816850382935736334) (lf 14227767363) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056381) (lf 9298077846437966217268) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 792716006044074006) (lf 15101304989) (lf 15101304989)) (node (lf 1729450434685173824) (lf 6493992582353198022670) (lf 1729450434685173824) (lf 1729450434685173824)))) (node (node (node (lf 1597587) (lf 3162439) (lf 738672809240461334) (lf 1597587)) (node (lf 24741897609229) (lf 10469621788) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172895966150788) (lf 138551351017536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044872) (lf 138001997692998) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5167751181) (lf 963859940924637212) (lf 8707691961886615994416) (lf 5167751181)) (node (lf 106114751783085) (lf 8855401012569777553438) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583948877) (lf 9150666047623862812768) (lf 7583948877) (lf 7583948877)) (node (lf 7584161841) (lf 7305649318299359805448) (lf 7584161841) (lf 7584161841))) (node (node (lf 1237015) (lf 954868685058244672) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8264961095818015064110) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150857) (lf 1130484879860072462) (lf 14430150857) (lf 14430150857)) (node (lf 1117028513516142774) (lf 6125057699778824273932) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 123158188507292) (lf 1135039058432458864) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 136351522422836) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 1130538756467507222) (lf 14967038111) (lf 14967038111)) (node (lf 3490065) (lf 9002803819577788989454) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 882787997316579350) (lf 10000375941)) (node (lf 97318390243469) (lf 7527046288075924013086) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 138551887888456) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 1108015258960576620) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5301854223) (lf 89620801503262) (lf 1071957873766760504) (lf 5301854223)) (node (lf 16308936883) (lf 8264952087519248678956) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1130481580922486792) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 9076626821371245559816) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 109962102161480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 11677581358) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1130512367651176462) (lf 761931) (lf 761931)) (node (lf 16712130805) (lf 7305739392490930634764) (lf 16712130805) (lf 16712130805))) (node (node (lf 11611185285) (lf 8855148809891132719132) (lf 11611185285) (lf 11611185285)) (node (lf 16980091037) (lf 1116992771199713334) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1130511269750145062) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 1107963581578412046) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 6789194542823244169252) (lf 4764917767)) (node (lf 61026184060967) (lf 9297969747952281223198) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 138552156323916) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 9076428662987640897544) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3288457225) (lf 1116987276527599660) (lf 9076861042636729712710) (lf 3288457225)) (node (lf 101716973740197) (lf 9298023798844391161900) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879316) (lf 137997836943368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641320661) (lf 9076861008551869251592) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302683) (lf 116553870327875) (lf 1302683) (lf 1302683)) (node (lf 136902151184565) (lf 100067638165556) (lf 136902151184565) (lf 136902151184565)) (node (lf 1663131) (lf 828747553519894548) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703836) (lf 6051198666989325418510) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12282290311) (lf 7527082315773431414812) (lf 12282290311) (lf 12282290311)) (node (lf 4362592313) (lf 131953610063926) (lf 4362592313) (lf 4362592313)) (node (lf 7315693637) (lf 96767425970224) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 7305658332095684329492) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1062930883168501780) (lf 1138821)) (node (lf 101166882275464) (lf 900805692616146972) (lf 101166882275464) (lf 101166882275464)) (node (lf 97926681115943860034904130) (lf 9298113881832055013440) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 1130538758749208632) (lf 6912794663) (lf 6912794663))) (node (node (lf 80396297311661228071944203) (lf 3383707) (lf 7231916401692590342182) (lf 80396297311661228071944203)) (node (lf 8781505959233624260750) (lf 8855355976573503766558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 123159530176596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 6124994647185017716744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425477) (lf 12080144436) (lf 5704425477) (lf 5704425477)) (node (lf 1499191) (lf 123156845821996) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 828747552983023628) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 8781316788803793485836) (lf 2023543) (lf 2023543))) (node (node (lf 10671546511) (lf 1135024762163740739) (lf 10671546511) (lf 10671546511)) (node (lf 2056383) (lf 12080234548) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 1130511268676403222) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 738668411193950222) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 747680008495218710) (lf 1409359877)) (node (lf 33538124849165) (lf 9150539909450900865052) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217785703672605851654) (lf 1008916274136858696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 1130534361642156102) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 1134996726765027356) (lf 9076689893756261417008) (lf 95118293049477)) (node (lf 132504104607919) (lf 9298167906335885885470) (lf 132504104607919) (lf 132504104607919)) (node (lf 647241) (lf 136354475212896) (lf 647241) (lf 647241)) (node (lf 132507124990128) (lf 7305658325498614562824) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5838725143) (lf 963877535526600768) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669463) (lf 864786791201767470) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711868617) (lf 738675560569667598) (lf 16711868617) (lf 16711868617)) (node (lf 1112522164304265398) (lf 7305649320498383061004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 319523) (lf 1135043456478969976) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 9150449851752004452406) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 828752501791981604) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 828740403741523982) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 9076689879462610255894) (lf 13221666949)) (node (lf 103915460010125) (lf 8855211861385427648542) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028805) (lf 8265096220299510841420) (lf 7047028805) (lf 7047028805)) (node (lf 132507057873069) (lf 5239505895649074839560) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 1135014319085289502) (lf 9076870042139403075640) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 7084369473998944649260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1130485978969063432) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 9002893888271801679880) (lf 2007157) (lf 2007157))) (node (node (lf 3825393685) (lf 1135017070347386952) (lf 3825393685) (lf 3825393685)) (node (lf 8120639543) (lf 8855446057362144362542) (lf 8120639543) (lf 8120639543)) (node (lf 1007699) (lf 1071941932995690510) (lf 1007699) (lf 1007699)) (node (lf 136905708437688) (lf 9076626823570268815372) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 15369281669) (lf 7084324429206577840156) (lf 15369281669) (lf 15369281669)) (node (lf 4362592287) (lf 9150539923744552026166) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1062940781927301158) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 6493929535256949604372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 8781442902787499622436) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 7527091324072197799966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996941) (lf 1008923970718318670) (lf 5167996941) (lf 5167996941)) (node (lf 8855504637150434525356) (lf 6789041405042750504968) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 106505) (lf 878307492130979886) (lf 1099009158747635816) (lf 106505)) (node (lf 134702322573461) (lf 7822338316140471222316) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916741) (lf 1130534357481406472) (lf 14295916741) (lf 14295916741)) (node (lf 134706483601589) (lf 6051171644292049518604) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478020865789331144716) (lf 136352529055822) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516157) (lf 7822284277342989189172) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 891797948303196180) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 7305577264003856629774) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005875364007) (lf 9150395794262824747036) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575609) (lf 900825483825446976) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 1130534360165761072) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 7305703368091958116372) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 9003083046053221351444) (lf 1138823)) (node (lf 11745468587) (lf 7822338307344378200092) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 9150593972437638709312) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 138001863475268) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 878296495806578716) (lf 891803992664358950) (lf 11476787339)) (node (lf 62125695688749) (lf 1008893184392675358) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302214727) (lf 9298276022413756923988) (lf 5302214727) (lf 5302214727)) (node (lf 925807) (lf 675614717875765256) (lf 925807) (lf 925807))) (node (node (lf 117108525670547) (lf 1008906383028650038) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508519) (lf 6715425586424339398702) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038103) (lf 1130511268005314572) (lf 14967038103) (lf 14967038103)) (node (lf 13798700558169410289718) (lf 6124994649384040972300) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14966579343) (lf 1080987066810892384) (lf 14966579343) (lf 14966579343)) (node (lf 1400987) (lf 9298113875234985246772) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 137998776467478) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 9076536752677232869390) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 9076590800270807924758) (lf 4630618117)) (node (lf 90673421184014633310388236) (lf 117658213859356) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1035945575462789314) (lf 9298113886230101524552) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15772246187) (lf 138004547862632) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095354028164) (lf 10469531676) (lf 7305793459875714990136) (lf 918820095354028164)) (node (lf 16174817457) (lf 136350046027806) (lf 16174817457) (lf 16174817457)) (node (lf 630857) (lf 138554572243056) (lf 630857) (lf 630857)) (node (lf 16175169712) (lf 7231916385199915925512) (lf 16175169712) (lf 16175169712))) (node (node (lf 118208171532435) (lf 1116998271643877440) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 105564793733166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950537) (lf 792718756098211854) (lf 16711950537) (lf 16711950537)) (node (lf 66528440393785) (lf 747674510937079820) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1400995) (lf 16912769148) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 7896107283534492270646) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 1062939682415673380) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 9076626824669780443150) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 9076861016248450646038) (lf 1006706695)) (node (lf 8707709976289488486564) (lf 8264925058224903012382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 9150548943038434689100) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 6124949611188743929864) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86871016292486) (lf 783720904101576748) (lf 9076689904751377694788) (lf 86871016292486)) (node (lf 31339638464533) (lf 9150404810258172526636) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 792718755695558664) (lf 16309182611) (lf 16309182611)) (node (lf 66528305913909) (lf 9002902895471056437256) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153933104447496) (lf 963882476215304259) (lf 153933104447496) (lf 153933104447496)) (node (lf 8120705081) (lf 131953073193006) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 1130538755930636302) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 9076680866765797359628) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 8855401025763917086774) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1130537658029604902) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 675621314945531924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3277175) (lf 7305739405685070168100) (lf 13355835527)) (node (lf 131403519221903) (lf 8855256897381701435422) (lf 131403519221903) (lf 131403519221903)) (node (lf 7315496973) (lf 1117015860944044110) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 8707502788712033533960) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 9076897092324469669996) (lf 1204243)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 1130538755527983112) (lf 16443482325) (lf 16443482325)) (node (lf 136905641205973) (lf 639588119879991308) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663780156267462668) (lf 1597518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 105565196386356) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 1130534358286712852) (lf 8389369941) (lf 8389369941)) (node (lf 8389533793) (lf 6493929531958414721038) (lf 8389533793) (lf 8389533793))) (node (node (lf 12416508069) (lf 7822239228152575868956) (lf 12416508069) (lf 12416508069)) (node (lf 12953526449) (lf 109964048269376) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 1130538758212337712) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 7305739396888977145876) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 6493992586751244533782) (lf 1204363)) (node (lf 15772016811) (lf 963856087936253980) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172896167502018) (lf 9298239982621621616704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 1130534361507938372) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 900809546141335580) (lf 9076861025044543668262) (lf 1155085)) (node (lf 62126769446957) (lf 10603839518) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731087) (lf 123159664394326) (lf 7449731087) (lf 7449731087)) (node (lf 62129722695729) (lf 9076473698983914684424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954848892909928580) (lf 12214362166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93694038668630720082395158) (lf 9150395804158429397038) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164759) (lf 137998105378828) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440055) (lf 7305586270103599759372) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15101075615) (lf 15033720928) (lf 15101075615) (lf 15101075615)) (node (lf 1548349) (lf 9298167918430513791028) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1098963531296833558) (lf 6376054815) (lf 6376054815)) (node (lf 3457291) (lf 9076545759876487626766) (lf 3457291) (lf 3457291)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 8707691947592964833302) (lf 9463472261)) (node (lf 97318390292621) (lf 131951865233436) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 123158724870216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 138005219033192) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453707908) (lf 810737553727979550) (lf 891813888269008952) (lf 918828892453707908)) (node (lf 7717969971) (lf 6715425585324827770924) (lf 7717969971) (lf 7717969971)) (node (lf 794697) (lf 138005084799003) (lf 794697) (lf 794697)) (node (lf 111830139851395719213236274) (lf 7305739390291907379208) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782210711) (lf 12886237248) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 112161863598126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354475983048) (lf 1130504671069667342) (lf 136354475983048) (lf 136354475983048)) (node (lf 8121131113) (lf 792710507210866700) (lf 8121131113) (lf 8121131113))) (node (node (lf 10773348923200854310916) (lf 6641539521041959993372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 8265060179407863906358) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1130500274633703462) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 891790798524825614) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 6789149506826970382372) (lf 1543626759)) (node (lf 8707709976289488437388) (lf 6715425577628246376478) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 110514207752328) (lf 123158993305676) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091565) (lf 7305541231908302716936) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783713206178758790) (lf 94568939372588) (lf 9076861041537218084932) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 7822284272944942678060) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51132995510293) (lf 1130511267736879112) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389300) (lf 1098953083654569992) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 237595) (lf 1135019269370642508) (lf 237595) (lf 237595)) (node (lf 12953526455) (lf 7527091336166825705524) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715)) (node (lf 8389566573) (lf 1107962482066784268) (lf 8389566573) (lf 8389566573))) (node (node (lf 10847144912192639614982) (lf 95667980976156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292319) (lf 8855446061760190873654) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 882802294390292528) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 6789140490831622602772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305793448880598712356) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 864777995108745246) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 16107044942) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 6051198663690790535176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 864790095440904244) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 9150539918246993887276) (lf 134702859460757) (lf 134702859460757)) (node (lf 16443416725) (lf 1130484879725854732) (lf 16443416725) (lf 16443416725)) (node (lf 139104664461493) (lf 6051198665889813790732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12684861581) (lf 1117009266760155220) (lf 12684861581) (lf 12684861581)) (node (lf 1564861) (lf 109963242962996) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1130493676490096662) (lf 8389369885) (lf 8389369885)) (node (lf 8121098305) (lf 675618016410648590) (lf 8121098305) (lf 8121098305))) (node (node (lf 12416508041) (lf 100066027552796) (lf 12416508041) (lf 12416508041)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1062950674377408539) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 7305793440084505690132) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548871) (lf 3473723) (lf 8781541973183208931348) (lf 548871)) (node (lf 101166882275492) (lf 9298023790048298139676) (lf 101166882275492) (lf 101166882275492)) (node (lf 1728707) (lf 12885540928) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1098979474550980664) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 3473789) (lf 1062939679261524004) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 109961766567966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629901) (lf 117661971955796) (lf 130306960629901) (lf 130306960629901)) (node (lf 131957436235950) (lf 666607518621007880) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1220629) (lf 1116991674574110772) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8855446056262632734764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 792718755963994124) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9150688575524852891828) (lf 7305577262904345001996) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960965571011592206) (lf 1080981565829988419) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564851) (lf 112162266251316) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1130500273559961622) (lf 14832804045) (lf 14832804045)) (node (lf 1729450434148171840) (lf 6789140487533087719438) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 9076536757075279380502) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 7896161312436369653788) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 1062958374113345606) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 42334217805837) (lf 963856087936163868) (lf 9076626843361478115376) (lf 42334217805837)) (node (lf 132503030849709) (lf 9150548917749667250206) (lf 132503030849709) (lf 132503030849709)) (node (lf 647245) (lf 9298240000213807661152) (lf 647245) (lf 647245)) (node (lf 7584161841) (lf 8707601867903835865096) (lf 7584161841) (lf 7584161841))) (node (node (lf 2080563219) (lf 954868679756505152) (lf 2080563219) (lf 2080563219)) (node (lf 105015777091735) (lf 9150404811357684154414) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711868629) (lf 698140415144149006) (lf 16711868629) (lf 16711868629)) (node (lf 1117028513516011702) (lf 6493992581253686394892) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15033958558) (lf 16107462768) (lf 15033958558) (lf 15033958558)) (node (lf 4094074925) (lf 138550545711156) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 747687708499165220) (lf 1843297) (lf 1843297)) (node (lf 3522835) (lf 9076590795872761413646) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 9076680872263355498518) (lf 11074117765)) (node (lf 130304007577765) (lf 774706002561171486) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028807) (lf 1008918473160114252) (lf 7047028807) (lf 7047028807)) (node (lf 110016824881924623630630988) (lf 1130537662861443182) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301985295) (lf 954852741804097566) (lf 1107986671322595384) (lf 5301985295)) (node (lf 12282388627) (lf 8855247897879028072492) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 698139315229851656) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 7305793433487435923464) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386419851398) (lf 109964249645128) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 66524279136309) (lf 8265096203806836424750) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 85221681463310) (lf 1007709) (lf 1007709)) (node (lf 136905775554745) (lf 828739304229896204) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15369347237) (lf 9297870667660967264284) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 1135007169977630774) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130512369261789222) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 9076861011850404134926) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 7231916400593078714404) (lf 4765048839)) (node (lf 61026184060943) (lf 98966650126366) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053954476615417994) (lf 1008922871206674510) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 5460875831733246869512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 122889) (lf 1135001675037114412) (lf 9076897071433748742214) (lf 122889)) (node (lf 134702591025331) (lf 105564659515436) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308434414017740820) (lf 1062934733338279944) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905641320629) (lf 9076870015751124008968) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269907) (lf 117653516173379) (lf 1269907) (lf 1269907)) (node (lf 16711622837) (lf 7379562419573154644020) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956932425629850) (lf 1130504671472320532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703804) (lf 6493920524759159963662) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15503646887) (lf 7822230220953321111580) (lf 15503646887) (lf 15503646887)) (node (lf 4362575929) (lf 9298276005921082507318) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 138000521297968) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 747678908983590932) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1098959680724336660) (lf 1204357)) (node (lf 101166882259080) (lf 7822320292945868685340) (lf 101166882259080) (lf 101166882259080)) (node (lf 97926681079912863791333380) (lf 116561118134336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 891820488761327684) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3211649) (lf 9076590809066900946982) (lf 9597722763)) (node (lf 1450033) (lf 9298077834343338311710) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464460) (lf 9150666041026793046100) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211049) (lf 6789077433839769534472) (lf 7584211049) (lf 7584211049))) (node (node (lf 5704687637) (lf 864791194952532022) (lf 5704687637) (lf 5704687637)) (node (lf 31339772796967) (lf 131952938975276) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134471) (lf 828739305504964620) (lf 14430134471) (lf 14430134471)) (node (lf 66528440148023) (lf 9002677717688710758412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12819095703) (lf 1135024766928781398) (lf 12819095703) (lf 12819095703)) (node (lf 1466539) (lf 7896161325630509187124) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 891797948437413910) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 8707601871202370748430) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 9076545764274534137878) (lf 2483101701)) (node (lf 59926403915789) (lf 9298113862040845713436) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 1080973869248528456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1130537660177088582) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 1134992876326379548) (lf 1062946276331290672) (lf 112710479093893)) (node (lf 12953460909) (lf 123155906297886) (lf 12953460909) (lf 12953460909)) (node (lf 794703) (lf 138553498501216) (lf 794703) (lf 794703)) (node (lf 132507124990128) (lf 747672311913824264) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5838921751) (lf 1008911880586788928) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 7822284274044454305838) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239497) (lf 738668412469018638) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 738667311682322444) (lf 2039929) (lf 2039929))) (node (node (lf 417827) (lf 16644333688) (lf 417827) (lf 417827)) (node (lf 8389107757) (lf 9298023804341949300790) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 1130504672546062372) (lf 827459) (lf 827459)) (node (lf 3490073) (lf 8707691943194918322190) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 1062931982680129558) (lf 13221798021)) (node (lf 130304812884133) (lf 9297933719155262193694) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899512329) (lf 9150539935839179931724) (lf 4899512329) (lf 4899512329)) (node (lf 139104127639757) (lf 5460866824533992112136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 10940039198) (lf 891820485338775620) (lf 96217938911371)) (node (lf 1482805) (lf 7527091331768779194412) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 738675560167014408) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415221) (lf 9076680864566774104072) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825393673) (lf 13422362691) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 9150593962542034059310) (lf 4362543157) (lf 4362543157)) (node (lf 679963) (lf 1130534357884059662) (lf 679963) (lf 679963)) (node (lf 2056315) (lf 7305793435686459179020) (lf 2056315) (lf 2056315))) (node (node (lf 125906229502117) (lf 7379472334386467536924) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 9298113876334496874550) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130533259983028262) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 6789077440436839301140) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 9002803831672416895012) (lf 13355786375)) (node (lf 97318524510351) (lf 819741998834958366) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710789) (lf 1080981565829988430) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 7231763262812585050120) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 401421) (lf 918841538044854318) (lf 1108016358136594536) (lf 401421)) (node (lf 103916265447589) (lf 8265060173910305767468) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416787) (lf 1098963530357309448) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028069) (lf 6493893502061884063756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164980977407000588) (lf 138549404860494) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499763) (lf 8265006135112823734324) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 8389599345) (lf 666610817155891214) (lf 8389599345) (lf 8389599345))) (node (node (lf 127005338427527) (lf 9297969746852769595420) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575601) (lf 7822320312737077985344) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 1098975076504469552) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 792714905257377812) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 9076870022348193775636) (lf 1204359)) (node (lf 11611234443) (lf 8265060165114212745244) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 9298167925027583557696) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 1062957274601717828) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 9076689888258703278118) (lf 13624270987)) (node (lf 4362477615) (lf 1080950779504345118) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 136353669906516) (lf 6375989319) (lf 6375989319)) (node (lf 7584210993) (lf 8707538817509052563464) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626117) (lf 1116992774085738550) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 7379508373079091216430) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650887) (lf 891797947766325260) (lf 16577650887) (lf 16577650887)) (node (lf 136905775538391) (lf 6493929530858903093260) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191210140077751713934) (lf 1080987063388209219) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056363) (lf 116560312827956) (lf 2056363) (lf 2056363)) (node (lf 6510338127) (lf 1062934734277804054) (lf 6510338127) (lf 6510338127)) (node (lf 3514795) (lf 6494001589552452780046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 7231952421693516349462) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 9150593952646429409308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 963880284776317062) (lf 116561655005256) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 138004682096744) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 774708756708950046) (lf 882806689014251576) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 138549069316126) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7584096333) (lf 138555109113976) (lf 7584096333) (lf 7584096333)) (node (lf 1990771) (lf 7305703361494888349704) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 1135012670153392192) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 900815588220796974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159665344712) (lf 792711607997562894) (lf 123159665344712) (lf 123159665344712)) (node (lf 8121147497) (lf 6789194529629104635916) (lf 8121147497) (lf 8121147497))) (node (node (lf 1466531) (lf 16912449603) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 8265042165009354391606) (lf 12953559197) (lf 12953559197)) (node (lf 942147) (lf 1130533259848810532) (lf 942147) (lf 942147)) (node (lf 3440925) (lf 7305793436785970806798) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 9076870023447705403414) (lf 1543577607)) (node (lf 8707655931444491223180) (lf 9150368773764572102686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 117661435084876) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 6493884492663606050824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95667109314694) (lf 878297596391964716) (lf 1062957271447568452) (lf 95667109314694)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 1130500272620437512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 9076689871766028861448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 153935386165268) (lf 1008918477656555596) (lf 153935386165268) (lf 153935386165268)) (node (lf 106115288719541) (lf 136351119769646) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 698140415546802196) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 891789699013197836) (lf 2056435) (lf 2056435))) (node (node (lf 10846928735012479320070) (lf 94568469331996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 9150548930943806783542) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1130538757541249062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 9002686729286012026900) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3342711) (lf 828752498369429540) (lf 11208417415)) (node (lf 131403384971431) (lf 9150404802561591132190) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 1135030259721961550) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 9002650693891923230728) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82814444134824463330082835) (lf 11678277678) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 1008900880974069804) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832803989) (lf 698136016963354636) (lf 14832803989) (lf 14832803989)) (node (lf 136905641205941) (lf 9002650696090946486284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312397) (lf 963886879429279828) (lf 10537312397) (lf 10537312397)) (node (lf 1007679) (lf 900818886755680308) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 1130537656821645332) (lf 6241820701) (lf 6241820701)) (node (lf 8389533761) (lf 6789077437138304417806) (lf 8389533761) (lf 8389533761))) (node (node (lf 11208532105) (lf 7896026204447548293148) (lf 11208532105) (lf 11208532105)) (node (lf 869299194305118384) (lf 7822338327135587500096) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 1130511270958104632) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 828743702276407316) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 6789140491931134230550) (lf 1335435)) (node (lf 8633859947400709554314) (lf 1080949679992717340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 131954281152576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196226605860044900) (lf 1130537660042870852) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5167489035) (lf 918841536836894748) (lf 7231952435987167510576) (lf 5167489035)) (node (lf 7583703085) (lf 9298113863140357341214) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556295) (lf 131955757547606) (lf 61028197556295) (lf 61028197556295)) (node (lf 925805) (lf 6125057697579801018376) (lf 925805) (lf 925805))) (node (node (lf 954862087519248530) (lf 900827140743299136) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855638) (lf 98967723868206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1062934733606715404) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 675616916899020812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15101075613) (lf 15033172035) (lf 15101075613) (lf 15101075613)) (node (lf 4362575925) (lf 123157382692916) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1130537656955863062) (lf 6375989279) (lf 6375989279)) (node (lf 3375377) (lf 6789194530728616263694) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 9002839852772854530070) (lf 10000343173)) (node (lf 130304007577771) (lf 9298275991627431346204) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 9150666034429723279432) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 1071986464089030764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 819744752982736926) (lf 8781541992974418231352) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 7379508371979579588652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 925769) (lf 698134917183275016) (lf 925769) (lf 925769)) (node (lf 16577896691) (lf 828737105206640648) (lf 16577896691) (lf 16577896691))) (node (node (lf 819742003734659206) (lf 12885450816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 1008901980485697582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354475966664) (lf 882790748645785614) (lf 136354475966664) (lf 136354475966664)) (node (lf 8121131065) (lf 9002803818478277361676) (lf 8121131065) (lf 8121131065))) (node (node (lf 10773348927598900822020) (lf 6715326497336932417564) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091061) (lf 112162400469046) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 828753601303609382) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 9076689875064563744782) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 7231871364596804927524) (lf 2617368583)) (node (lf 1433647) (lf 810734799580200990) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 131955086458956) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 630578721601978376) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1006739465) (lf 107213927071788) (lf 1062958370959196230) (lf 1006739465)) (node (lf 93091568025198314593337380) (lf 8265006130714777223212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 891797947497889800) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 1107960283043528712) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 253979) (lf 13691543628) (lf 253979) (lf 253979)) (node (lf 136902151184567) (lf 819754093462863924) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 8389566557) (lf 9076861010750892507148) (lf 8389566557) (lf 8389566557))) (node (node (lf 12282355879) (lf 6715425576528734748700) (lf 12282355879) (lf 12282355879)) (node (lf 12819226783) (lf 9150593966940080570422) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1130511270421233712) (lf 7047258181) (lf 7047258181)) (node (lf 3375405) (lf 7305649324896429572116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3375485) (lf 882795693897973796) (lf 1122313)) (node (lf 131403384938639) (lf 9150449838557864919070) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1135043453861691470) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268774) (lf 6124985639985762959368) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013723795) (lf 900818892459933748) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 116559775957036) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 738675560435449868) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 6124985642184786214924) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832345229) (lf 1135023665269669972) (lf 14832345229) (lf 14832345229)) (node (lf 1548467) (lf 7822338320538517733428) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 747682760361295894) (lf 15101305045) (lf 15101305045)) (node (lf 8120967233) (lf 9002686725987477143566) (lf 8120967233) (lf 8120967233))) (node (node (lf 12416589989) (lf 7527136358968959959068) (lf 12416589989) (lf 12416589989)) (node (lf 680003) (lf 1008911876090347584) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1062950677531951160) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 882786897804951572) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 9002902902068126203924) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 105563585773596) (lf 96768164659336) (lf 96768164659336)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1130537659237564472) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 3506557) (lf 9076861023945032040484) (lf 109960357789828)) (node (lf 8781505959783715651726) (lf 918821190637289502) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472097464516) (lf 9150593983432754987092) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131407344877742) (lf 9076464691784659927048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3557007381) (lf 1135006073083625524) (lf 3557007381) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 9150593961442522431532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1130500272888872972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298262528114529304756) (lf 666609717644263436) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399830) (lf 1117010363385823299) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564843) (lf 1008905279020580916) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 828747553654112278) (lf 16980353237) (lf 16980353237)) (node (lf 1729448235124916288) (lf 7231862345302922264590) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 1089541) (lf 3293511) (lf 6494001593950499291158) (lf 1089541)) (node (lf 59926672416805) (lf 8265096193911231774748) (lf 59926672416805) (lf 59926672416805)) (node (lf 47834058006599) (lf 112163608428616) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 1008892084880957468) (lf 7305793455477668479024) (lf 95118293049483)) (node (lf 12953460911) (lf 117658348077086) (lf 12953460911) (lf 12953460911)) (node (lf 6510207049) (lf 131956428636256) (lf 6510207049) (lf 6510207049)) (node (lf 132507192107185) (lf 6789149491433807593480) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080563207) (lf 963875884313002048) (lf 2080563207) (lf 2080563207)) (node (lf 135802505339063) (lf 9297978763947629002798) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101255881) (lf 1130485979371716622) (lf 15101255881) (lf 15101255881)) (node (lf 9150697582724241866934) (lf 6789140486433576091660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15033958556) (lf 16107044931) (lf 15033958556) (lf 15033958556)) (node (lf 4094074909) (lf 7527136373262611120182) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 792723704772952100) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 7231952417295469838350) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 891795196571336726) (lf 13221601413)) (node (lf 103915728511117) (lf 7895981169550786134046) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528713) (lf 1080976068271784012) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091627) (lf 1130538762373087342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 25840603750411) (lf 1116982328389730334) (lf 9003074058645175894072) (lf 25840603750411)) (node (lf 16308953267) (lf 9297969755648862617644) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 1130484879457419272) (lf 7718215763) (lf 7718215763)) (node (lf 16309182643) (lf 882780300735184904) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551422750854) (lf 954873083104755784) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 9150539919346505515054) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 137998239596558) (lf 778323) (lf 778323)) (node (lf 16712130745) (lf 8707691942095406694412) (lf 16712130745) (lf 16712130745))) (node (node (lf 12148056197) (lf 86871887822876) (lf 12148056197) (lf 12148056197)) (node (lf 4362592311) (lf 12214452278) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 91269867831334) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 9076870019049658892302) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3424627) (lf 7305703376888051138596) (lf 9597689991)) (node (lf 61026049777679) (lf 7084369466302363254814) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 1080980466318344270) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 5534662808028219293704) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 401423) (lf 11544059948) (lf 1071986461069115496) (lf 401423)) (node (lf 99517816152213) (lf 7527172396562072010796) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 1130533257969762312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576213) (lf 5460875833932270125068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 131954482479182) (lf 1269899) (lf 1269899)) (node (lf 16711688377) (lf 7527136372163099492404) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 882790749048438804) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 6789068429939049660430) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15503515783) (lf 7896017197248293535772) (lf 15503515783) (lf 15503515783)) (node (lf 4362543153) (lf 136351656640566) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 1062946279485440048) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 9002758786880050085908) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1107966880113295380) (lf 1335429)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 117660629778496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3244417) (lf 9076626837863919976486) (lf 11476770955)) (node (lf 35737416622125) (lf 112160789856286) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 9298239993616737894484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211049) (lf 7231799291609604079624) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801187861) (lf 100066497511478) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 136350985551916) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134423) (lf 1130504670935449612) (lf 14430134423) (lf 14430134423)) (node (lf 13798705064518622167094) (lf 9076464693983683182604) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 14966579351) (lf 14362001475) (lf 14966579351) (lf 14966579351)) (node (lf 1466523) (lf 8265096207105371308084) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 1130512368188047382) (lf 16980353181) (lf 16980353181)) (node (lf 3318163) (lf 8781388847497343172622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 6789194535126662774806) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 116558702215196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821735768159698950) (lf 13422411848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 1130538759688732742) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 1135014318951071772) (lf 1107982273276084272) (lf 112711552966797)) (node (lf 16174686381) (lf 9298239963929923944478) (lf 16174686381) (lf 16174686381)) (node (lf 925775) (lf 9298276037806919712880) (lf 925775) (lf 925775)) (node (lf 132507124990128) (lf 8707610875103090622472) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 47832447049751) (lf 1008911876090257472) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 8265006131814288850990) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711950549) (lf 747682759824424974) (lf 16711950549) (lf 16711950549)) (node (lf 8121147509) (lf 6789149493632830849036) (lf 8121147509) (lf 8121147509))) (node (node (lf 1351843) (lf 16643981379) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 105565330604086) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 882795697320525860) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 8781478919489890746382) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 1098960780235964438) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 116561923440716) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 5534653800828964536328) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 10603749406) (lf 8707755023276515573828) (lf 96217938911367)) (node (lf 31339638579237) (lf 819749695416352812) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867093) (lf 891787499989942280) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3825377289) (lf 13423370312) (lf 3825377289) (lf 3825377289)) (node (lf 66524816023605) (lf 9298167915131978907694) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 1130537656418992142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 882782499758440460) (lf 1024123) (lf 1024123))) (node (node (lf 125906229436549) (lf 7527046286976412385308) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309023) (lf 116560447045686) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 1071947981182058534) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 7231799298206673846292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3342709) (lf 9076590807967389319204) (lf 10134610055)) (node (lf 97318524477583) (lf 7822239229252087496734) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315497029) (lf 1117010363385823310) (lf 7315497029) (lf 7315497029)) (node (lf 9298226494919463764140) (lf 7305550239107557474312) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 401417) (lf 95668451000366) (lf 1108019656671527016) (lf 401417)) (node (lf 134702859493557) (lf 9150503889449974857772) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916693) (lf 1130537656016338952) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028053) (lf 6789041407241773760524) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020038606868) (lf 138551552344142) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499755) (lf 9150449850652492824628) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 137998642249748) (lf 6510321693) (lf 6510321693)) (node (lf 8389599329) (lf 6051207674188580175886) (lf 8389599329) (lf 8389599329))) (node (node (lf 8486322024707295297670) (lf 98966515908636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 8265042170506912530496) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 1130537658700693552) (lf 15906676933) (lf 15906676933)) (node (lf 3326259) (lf 9002803822876323872788) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 9076897043945958047764) (lf 1335431)) (node (lf 15772000427) (lf 9150503880653881835548) (lf 15772000427) (lf 15772000427)) (node (lf 112713432342661) (lf 123158187999296) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 1130533261996294212) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 819744752848519196) (lf 1062940778773151782) (lf 13624500363)) (node (lf 7583703087) (lf 1116979577060179998) (lf 7583703087) (lf 7583703087)) (node (lf 7449731143) (lf 138552693194836) (lf 7449731143) (lf 7449731143)) (node (lf 7584194665) (lf 8781325793804024987656) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136348821) (lf 1135007172595253302) (lf 117110136348821) (lf 117110136348821)) (node (lf 30239992635415) (lf 7527082325669036064814) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430036119) (lf 1130512367516958732) (lf 14430036119) (lf 14430036119)) (node (lf 136905775538359) (lf 6789077436038792790028) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12953313437) (lf 1117015863829921888) (lf 12953313437) (lf 12953313437)) (node (lf 2056347) (lf 117659824472116) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1130533258909286422) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 6789149494732342476814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 7305739397988488773654) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 9298167905236374257692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035937878814244998) (lf 9298122893429356281928) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478797) (lf 138005084799080) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828892453707914) (lf 878296495940796446) (lf 8707746009480191049784) (lf 918828892453707914)) (node (lf 1466419) (lf 7822203208151649861676) (lf 1466419) (lf 1466419)) (node (lf 794701) (lf 137997836312584) (lf 794701) (lf 794701)) (node (lf 7986913395) (lf 9002803816279254106120) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 1135012667535679552) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354475983060) (lf 1130500273023090702) (lf 136354475983060) (lf 136354475983060)) (node (lf 8121147449) (lf 7231916387398939181068) (lf 8121147449) (lf 8121147449))) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 109963377180726) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1130537657895387172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 882783599270068238) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 9076897045045469675542) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 9297942726354516951070) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490512009) (lf 9150593979034708475980) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823917) (lf 6789032397843495747592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95668115988618) (lf 918828892922937388) (lf 1098986069003403332) (lf 95668115988618)) (node (lf 64325255864341) (lf 7527136367765052981292) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1130504670667014152) (lf 1744981) (lf 1744981)) (node (lf 64328208916533) (lf 1062924286098735112) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 153935386165256) (lf 1008918473160097859) (lf 153935386165256) (lf 153935386165256)) (node (lf 12416639157) (lf 138550143057966) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1130485979774369812) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1062926485121990668) (lf 2056427) (lf 2056427))) (node (node (lf 10847144912193109418018) (lf 8264925057125391384604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 9298122883533751631926) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 828759098861748272) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 9076473705580984451092) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 8707691955289546227748) (lf 13355901063)) (node (lf 131403384971407) (lf 9297978755151535980574) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 15033172046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076637231) (lf 9076437670186895654920) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 11543363628) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416773) (lf 698139315498287116) (lf 16443416773) (lf 16443416773)) (node (lf 136905641074869) (lf 9076437672385918910476) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12684861589) (lf 963886874261880899) (lf 12684861589) (lf 12684861589)) (node (lf 417835) (lf 7822320306140008218676) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1130538756333289492) (lf 8389369933) (lf 8389369933)) (node (lf 8389402689) (lf 7231799294908138962958) (lf 8389402689) (lf 8389402689))) (node (node (lf 12416589991) (lf 9150404801462079504412) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 9150503900445091135552) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1130512370469748792) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 9002839851673342902292) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 7231862349700968775702) (lf 1597579)) (node (lf 1417261) (lf 1116978477548552220) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 9298276011418640646208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 1130538759554515012) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3020136461) (lf 954852741669879836) (lf 7305739412282139934768) (lf 3020136461)) (node (lf 7583834161) (lf 116558836432926) (lf 7583834161) (lf 7583834161)) (node (lf 61028197523471) (lf 136353804124246) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194609) (lf 6789140484234552836104) (lf 7584194609) (lf 7584194609))) (node (node (lf 954862087049461892) (lf 918841539252813888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 7084369475098456277038) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1130533258238197772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 8707538819708075819020) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12886196380) (lf 15033983072) (lf 12886196380) (lf 12886196380)) (node (lf 4362575917) (lf 9298239976024551850036) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1107970730551590934) (lf 15101321431) (lf 15101321431)) (node (lf 3408145) (lf 7231916388498450808846) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3539287) (lf 9076626829067826954262) (lf 11074084997)) (node (lf 130303739125925) (lf 136349911810076) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528773) (lf 131954818023496) (lf 4899528773) (lf 4899528773)) (node (lf 62129722466349) (lf 1130537662727225452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3154239499) (lf 864780749256523806) (lf 9076689898154307928120) (lf 3154239499)) (node (lf 12282405043) (lf 7527082324569524437036) (lf 12282405043) (lf 12282405043)) (node (lf 925793) (lf 1130480481410842632) (lf 925793) (lf 925793)) (node (lf 16443662547) (lf 8781478916191355863048) (lf 16443662547) (lf 16443662547))) (node (node (lf 963857191810515078) (lf 13087801408) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 1116988373153202222) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130511268139532302) (lf 778333) (lf 778333)) (node (lf 66528306077753) (lf 9076590794773249785868) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414894044026257412) (lf 7526983236581629083676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 963870381587415094) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1130504672680280102) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 1071934784022577166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 7305658340891777351716) (lf 4764852231)) (node (lf 26941189349415) (lf 7822230222052832739358) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302231115) (lf 9298276018015710412876) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 8707493781512778776584) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288457229) (lf 954857689941966892) (lf 1098987168515031110) (lf 3288457229)) (node (lf 93091568025198314593337364) (lf 8855301941074556616748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 1130512367248523272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 112434676557187076642734132) (lf 8781713103371979554824) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 221203) (lf 13690830915) (lf 221203) (lf 221203)) (node (lf 16711622839) (lf 7896026217641687826484) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 792718756500865044) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 9076897039547911536652) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745419399) (lf 7084360458003596869660) (lf 11745419399) (lf 11745419399)) (node (lf 864796144030826654) (lf 9298167919530025418806) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258149) (lf 891809493645049904) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 738671709728833556) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73733) (lf 3391869) (lf 891802893152731172) (lf 73733)) (node (lf 131404458745999) (lf 105563719991326) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629957) (lf 16643981390) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080995317913796782) (lf 6789068426640514777096) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 8855401020266358947884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1130493675819008012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 6493920523659648335884) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8117414155484147122316) (lf 1135023662652096579) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 8855355988668131672116) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 1130494776001740822) (lf 15101305037) (lf 15101305037)) (node (lf 7584096321) (lf 9076473702282449567758) (lf 7584096321) (lf 7584096321))) (node (node (lf 11879620745) (lf 7822284264148849655836) (lf 11879620745) (lf 11879620745)) (node (lf 1614019) (lf 1080969471202017344) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1130533261190987832) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 9002893894868871446548) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p34063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49de02080868fff222c3ff837895e31d6c578523b835648ea93ac0af023549ce35e8720a4e3180c24f91d0a4df1c7419c526d89f614f2935c03d010d49a61d9825088430ffc210526786fe0a02932c03b010d455e8ab80d0a4c70c440ed525587fe011c92a52618a320cac0a051d58356475292fc175033d49760c580d2a4b7171c2e48024a4b30fe418c8607247a489e9138826a4af062c8ec52558906107a240c48108f61592929c25d01a949460ba8043016508f6136823d01260872427c6c10731207e43d884f0b6d1e3e3c7881ea49f012c8f5524d811a0352925c1ab00ae475630491d4a4930fdc017840ea48f0c2c0a152458d7a1c8a921c7a30f7d490610d8398a47f06ac304831903b548f60d5860b03b548ee13081d88e4f0fe40d5860b03b610b418585010e4d48e612e80daa46f209c91381d8a46b05d402180ba90bb21743ed5233801200642f984f7084148c60ba8009002a091e27c811a8477091c11d8398a45f04b4216522da26a2092915c009002a48a627d82f5023d489e42587d8a44b092424180b4a447176431052218c1a1cac90fc5cb0d0d144e289850f0ac9487631091d1243746c4429521984c6076290bc5cb0dfd48560c58140a29f01e48a752138be613dc8dd468587fe1a12908c04302ea477a907c31924012176404885d0c39181e3038503085948360c791ec8677184c036843886730ce41c2833aa41700ec39451a78352469a904c6ff058619c2900c1ab2401481e0d5831303b647143115205801a002409e5203801204fa900c60100c2076a219c6bd0e8a1c9a184c40108650c16184837d060947fe28a8432828b0e8c1ce839f158d05060a2801502811c2607b81188e071b543688a2a8ce31c242de87028cdb19c42dd866c8fc321943f051fd8da21b4c60551fb8bfe18828fcc21104d547de2fb81d0a3eb0cc41958204a3e718a433f51f1811a02c20f7c3db07ba07ba8f7c3d9066547b607b813ea25317bc89441bb835200c411681baa3d703dc08f51e9822e0c0a8f3c6b323cb18a433751e3811a0342394c08d01691c9639285c50e5147860d8861503dd1ff643b87fca3bf023405951dd82ce058405944cd899a1b228edc6d910aa21a643d8868a3b3023406951d78366085401251d58626076a8e9c60b23a30fe421551cf87f2019421647cd8f9a21ae431886aa39b0afc1cc51cb8096046a8e4c1b10c2217528e3c61f03b247163418852a30700548c151c388a2111466f51c184260a028dfce0705a635d28dec883106721dc41951bb87fe11640208420a37317543aa86c30ac946de64c84ad18d946d61fb840ca36700c401c8f0288530fe421451b190f2208a8d7c1a9037546b60348086a3531d548d451ab87ee1774225840ca3531afc2b251a785a6177c01a81bca34b1bf43b340bb81ee046a05bc0b7001602ea8d1c15d079e04a40c351a182ba0f440658188a33f1be437385d4a33b166c0ae812b030a466e28391998f261f028cbcca70eda32aa8cacc17194e1dd465647698b161da2090c7530ece1da435e85ed0ba9047608e800d02411e2e025841c8f13001c3c58788a32701dc8c947ab90ee1eaa8c9c4010a3a184c21d4fc78bf617f47e351918d2217ec311518f8bbe06ea8c6c4fb0a6d462e2fd868d0c4546261da81a0a30f062c8c2c13f2307006c0695161834a160c0cf4005800a00048b05181858e0e628bfc585091945f615f8334a2bb062c8ae80d0a2f7012c08f51798a2e10ea8aec01b027d2bbe1de83c103a1285e0b0915c93a72bbc50b80a313a545de07b8142a2eb0ffc0d7804d004921b62f7847f08351e3e3c7886c9a9735346a58564a2e71f2c42a51718bee013420f516f9096207a8b6c18b027a006c068516b832e0ad23e5c87b0f9545a60c580d6a2cf1af4393516581f20e628b1c0f722a3012417e811e8fa3062c8a847918f221f4204cc167013145862ee8621225a103a8afc09501a545762b2838302fd10d62008434886f100421b515b8c1e185c141514f8802453a8acd12b1a65455e00d8146a2ab2c3c3b78b10a2a70f541fa515181a6006c09e514f8c2e10da8a6c1b103dd452e1d883f4a29303dc09e51478c264516200843aa287100430b843aa28306c430b81eea27f0ecc1fa486190e2218289ec6bd0dfd1fe62bf84888f2f1e5c3fc488f90e2223a89dc58122730ef489bc7530ed144d643d88189073222c41c47df91021f7a3c9c793107944ce15383f4a263207c42587cea25f1fd443b87b4a25b206443d8854a257058c0b380d2a25318a433451278fea21dc441512584260a0a331c2130cc6071412951238b721c8a890c5c50b9619f288fc5b90b7619f288ed0f7110d446e3068722a2330cf41c6828aa22f06cc0da8398a22b084c12b51138fa621e440b511188c615923ccc7990ff60c7287ec3c721f91ece40687a391021eca3cac7950f45443e0e083b904a1443616f880d0fe722043f9510b880610142b25109898a141a883c63d0469441615f910384260ee41cc510182b615ec0b750ff8f3220e428350fd85720c72342c5f308411a0e43c87d281b31a0c2e1868481af035c00980d890271e5c40947e990ca1fa23f2c88b0fc921fe440887ea1f7202c3dec88b0f791f1642687c4a1f30ee412950f78f2a1ee23cfc7b311021e7a577c09f01422bba87ac461090d) (ReplayFast.packedGroup 6 0x3caa5bac20310ce49ec956803b010e004c614812d02562ec47ec83db0666065415f85a116ea30ac25f8c2d05660abc5f5884d069a4b74903905a9fb32a0c09692b302ea4b749038fd920b54b76839814b1fb94ace0cf82ad01614ab607092dd1e564bc4793501d840640848119019203a126496492072362214c1a592598d42188a91bc3db0329219e43392371f0201ac43292aca46f49ec4338f6f255a3e2c91b806d06764af430092131f263e3c7c883190e621a3c2ed885d24011b7e1bd833c8bc317843ad86de9fb3052c7ec4867a5ca219c10180e724b148c6300860b20fd219e972916d008249ec04380e125ee4acc96f916d2462052c43352f79e5a111479552f580824afa979d1d12436188a8aed01900ba40848ae901aa5e30c4490352ef8582040a976c2c50205201e403881aa5d7408c80e901f204a40642ee805d10954ba63e3854e8c4b214c311c6250b56188a973c4fd0d094b96036843490a31ce442852e38592040a970c46301314b7e8118445204144661ec9118a5b70e3419e52d988e246d293dd1ad00760104013800d00d2050c185927b25b24b6c7c58f891dd63e1c2ff918f102e44d43418855247a4b347c086a503f23e0a96dd2d900d246b4020803b001a050c185927b25b6126490392dd81ce038479281f91e454b6e0708f2aa5b301a421a52d7a25a4b3296ad1c5259949ee21a916da2da41fc225907a987b3e0c7c586a5104649ec7c886b30e7630f2969d2cd0bba00dc42a91352541420630f92cd0bb241ec4119080a5a317fc8e8529780ba4a5a967c60103b14b362ee861ea57b183c21c52b3a0ea111483952ad9f1611147c452a58e62187292cd067088a41a291bcf8b08963e1a903d1d3234b489c91e518f88e246aa8b6c445087e41f28aec60b04c221ce43991d2a20f176c39f8624a1fb17bc20f488ba592182c13088729103448439048778932125c7c7487390521f6c0ec4871a0ce1a9483f48679fbe11147ee48658c2e10e2393c0650e4d218e88592a490a31804903484d80864af2283c6010a0d212e30092ac8c07180c91b484980de45b2423c06f22b91f4603787d0908b0eb4883484380ea4aca420c06524b1181e1fc8606835306a48c748358ea646920b7c15b02dd060e0ae8182831305740c4475f8e9e1d7a0dcc1a9037106fe0d481be837b06a40de417182b605c20b9c15b02e505ae0ad816a82db056c0b6440b87ee102a208c3f7082120561a090fc830f05740c3418582ba06120eac1ab03a910b61fc842c83b306ac0ec41d78356075a331c2a10cc510be1fc842e81eb205407a47c7902a1f1a3ddc8150f751ebe40a87ae9013213441a47ad909a1eb23c6c8090f19001e4258006904f212c413408b90ca022a415c86510551e8643287a08d7721dc35d47f590ee1fd23f7c8810fdd1e6e440879a9003222c40047fb91161fea416c86310e5201e438882c8d77219c35d45b790a216da2a7c8490a9d2016422854e9007211c2a748019082153a3f7c8430a9d0de640383788fdb200c1bc47a5900a0de23cdc80106f10af63f682bc8f1b1fbc15e40f58f4a03d2045c79b0115001e3c68006a597172c33452c98c160194963c49923a14b163078308a4e3017c938523d80ca48f219dc401067507be0d881eea3ef06bc8fb44cd8eaa13320ddc5e50375474e03291d2a36700d48d947698ea61da28d0c59d23411e2e1ff878a95df06bc577486d87fe21b2081c16502051b263aa86c8843b06cc10e4465880611920bfc16102fd07460d781d0883b0ffc20e442387fe108a3b3c7530ecd1d963a987648ec71d4c3b14439880210e2165c1b50595135620284d4832b058c0ca476b8ea61daa20fc3ff083d106e1ff841aa507184c941423d836608f28a0c079228145c61ff9170a587017c0328f80a5830e341c38334a55704ec0ee80d6a4ef1a2433e42eb80d249da0edc60103564aac0ed425b85d60e6212ac25506fe096a95fc06d010d4af60ba92bb82324ae600d80b0a56f183c21b525588ae100428a833aa45f18a4333487983020692411c5ef24a91f4e0d585ff07f247ec42988790fa6208c91781daa20b0f6488247b98f720de44268806a56703dc95947db90121f6a95ac3dd03494ace1988142a56300f48d652af88c612328e3c31f073121ee020883d80ce021a40cc00b01a9141e0d582630d22471a26cd1c50c3d10ae413884b10b61a8c30f440d806e0fe43ea87db10f6202440c88290819103e01b83f910aa214c43d88791032208c206c40d081e10b421584db09b2166422f854f107a141a956c73923aa4aae8e28620a30f01a48c352a9a436187a953c74123f5459e3a19166a3ff184c8ff4831910220c23d9c7b307d14a968d4856501fe1352951c3bb034d4a861fb840ea4f71d2493d529f8356076a931c1ab0c02498a11ec62d04794a761de8398a46f06ac9388267246d4a6e12e924c8877100421d52198356486294cd14f067110ee03c843a907b20f443b8844a52f180491d529580e64512949c5dd0bf61a4430f52918bb61cec8fd51798802185c8bc528f80f2450a946c361034d4a2e3ad8caea513176434d861ea50f1f6c2db880910a14a162778564a507100403b851d08714a061f0819e90bf21ec42f527f8bce137436e527d887a021a93dc4f70a7121be3ed86dd101221ba93cc18b027d)) (q (ReplayFast.packedGroup 6 0x134c362810289eb17fc42a8853226a46c48d584a523a110ce27a92848117022c0358d2d0866450c7c44787859a0472219c433087a34b40458f8b0bfe07ec7c281f91f061a947928857111e214c8d88855226a03b477584591f0e1774794887723a2000403191ab25423dbc25b84d7246a3d8c26e8f911f1e3e4c39c87869f1f18547c74f299f1611647c385dd087a17fc0fd8f8503f23e0c3528f2510ae223c42991b110aa44d40768eeb010a18443a08f291ede018c30390191f26129420591ab09ae00dc7b18175023a046c160801b01620ee4180874324e53ca63a080ed1dd61a9421e8f29096e1e1a7c7c33122cd1e1e1f387869e53177420591ab09ae00dc91a8f629a5b022c0fd8f8f086610f479484591a5a039c834424184822efe3168bbea03f0f4c1fa4d2d80be12642ff91d12362214c80c8d2d259a1d048384d2d8d4a34b280cc5ff23a246c44299019203b1a9431150199a5241927edc2bf05fd3e3e2198457011607e480e4f8184361752794c1f9011534b6834874120c513f627e84229a5317fc2ee921c97d718c45dfc08f04391c261da83b10e11220630688809523067c8b0817e9117169425f91b690cf11bc8d548038b4a0682393ca9102522efa2bec5810ec5141e03491ec89b7183c8a243218642050a24ac06124c5103640087b0811710cc21e840d01163e2c83090692032124e02e888a881f15f42b2408b881a10cc21e808b081e1cb42498f811f06018430086a508ae3e244208f9308b23e1c2ee92cd0a0e214c7c786832362183439386bd0e763e42207c43d08ae103c7c08f8900c22fac3e9440f80b6219c82c905f0d4a1264794408b881a10cc041843d0116115c2498d2d1a523dbc7c08f831f12180435292c308b23e1c2ee92cd10a61a0c8d8923d085a0c2c3869177081e3d8a249c433081a115c21e849320b2417c352849900be17fc8e891b110a64b3422c905c892710f430080e720ce4b2422c91b120ee419212fd2970d4a4b52045c083087a115c7ed8d2d1a523dbc7c08f831f1206ac30086a507f24b0c311885510a644d434191b1247a07648e9842d0616097c249849522ee050c7b180f308b23e1c80d803725a61e2426d84c50116200a7edc86720b2417c352849900be3ca62ff92f290cf219c794906690cf4a5c35286830c491036219843d040610344338f8b20c241d47ed901988ae41fa7edc49925e13e360ba811c90cf10341018433087a219c7c08f8500c20c447958beb8bb617745f54867881a10cc04188671f1a17e42ff914520bd3e36101905b0e82116482e85dd00b610f431088532362115c963905e90cf080c21e860108b2219c838845720e6457496448678c02016c21e92630fb21a0c41388532592115c841440d840610cc0418085087a219c6968d291ede3e047c58f850c02115c7c492c31f1a3bac22c8f870bba212c795830b0286050400d80f71ec6103420781d91e4a188412e916a9f1b080c7c284571f12180421e84591f0e177480d884b102e44d47c98683236221540ec91d31e4a097443b86890d3218348f98f8c9e4f135c91a4867886610f44339023203218047939021259246c442984592102407a793c203010610f422a914725d5219e10184330106021421e8f2710ce41bc7ed907f20c241f41fc849900be4b240d59231240e2094414830b0fb6050c0ec80f301ee3f7c01b80bf0f113f6e7ed905f20ba126402f85ff23a245768d8907790a642027edd23122ba41cc838849925921774903882523620c2c89a885302864b3400d80f70d323f6c83b80370492463a8aec05d244e050c185915d253d489e02e801b02ca03f407b915d253e0c2c0a087411e5236c483d8fdd0bba00dc3108855031a44d411d918fa36a119c05a516b8e5a1a2434c8725210e09248b580b0a2bb1f64341882710a64b24841d07b21031a84966506f88b210ca794d2c923623ca2836c57f090d3cae3a081da9e53214c92c4f27840610cc21e886720da3c9c22c80e11e563c8c79492c90bba46c442992a69e4f0384793506d81c23cb2433c457086710cc433806b03f23e0c93280ed1dd53c9630f92cd0bb62fae7c392131f21219e93d886708662fac02d806b10ca07ec0fc901d0932039c83490630bfe49948e88f25104a46c489a885320364194909906d20d7176c39f8620a03b039c833501b8066463a61ec7410c452fae0fc80e720352ece1e98a8387ea0df41994a698bce4a82438c871150604a45d94871825a04ac5344433886649ec7b78f8110ce3e2c4388f830d4a4b947c488411f2618041028beb01da12947758747187a14e47c384d70bba4b34896840a9fb34a7c913842c985b169c0ca4beb8d4a4b947c4860123a603b48d88eeb10a64b3430f8f870bb2208c7c64bb1825a10b2438c4331f1649ec4338f6f1f0221c47c4860100c2080c7c2926325e21a0c429814b1ec600f425792cd0c3e3e1c2eb8b7589f21082438c06100da0cec95e8f931f1e1a3c42882031f0910ce972886724f62dd4219849920fe417c43890670c024a5c3418853259a187c83d85db2426420a219cbb100b60814073906920ce41642ff8603240e4b24420906b061646c483788530c1a10cc83685db0d42187a5d8d021093245725bad2e510ce49ec101901d00b62dd424c907f20be41cc30092630d06214c07084af2102) (q (ReplayFast.packedGroup 6 0x44da979c7e504d14bae36a82dea5cf134408152df876e44da96ed28310ca0cd2923c767226e17b4923866aa5b34b5413552d78e9e310a96ac7c50fd5449e89382dc82e74b0c88e8172a5a7074c10248098fc643dc0b947f18bea17c43b5454d85be1fc43fb87ff1012153427152c784220a4c11a52c38c8615dc3af52b3878644da955c7df0fe64aaa110c37704420b72956c37105bd4aae11a837705bd4aa63788766a54f151c271529d83d247ba94dc6570c961752942c1c105820bfa8abc3c122ad49f60e082fea4f70afc18152638dde48aa92ec5ef084149660f18332a4570f048b3c5810ecd45863fe87c0a2af16048715151906e1e5c17050f38f7620da874c1c10601438e32d9136a1930bd433850b18c1a1c8284dc6130611421e8d48704a0a7041c0b75029a24e0b7a808c38704a513b627685649fb3043c0b941519eba05427c3c4650ac93d763d187a89e5307741404ee380ee10d2755c7a10f85015602a8eab00ca018c7454eab80aa3aac0308e9080ab015402b80592051390e30581d89c831c1437f82bf25391246280855080a7014c7c390e2845703e4165405389223b8c874844900a608ac84347d380e23ca23d2c4fb22a115460c5806f22ad08ae2488ee322c2459c2488ee303fa07c4864909b029a053c829901100de3f62029d0e922ce12440db85df1f0e438c02980710412459c037905300e2426c2488ee3089201643e98149202248ac39d90f280a7124477190e91f0e438c22485ff00b2459c2a88f5d01d2014c84d822b0f921a0c8d8923d085a14040968f8520a5014e2488ee301d242c48b380531e5209f40fb90c9029a414c95588468aa312440db916700a602342a8820704fa0352115d0e909223b8c01681a9044608ac10f85df037a014c8b390b104e606dc05e86731c82390c0e9860104121e9434188530c3e1a241f982b48f4b180402b92cf253e0ae41e6826b0fd21e927c3d16700e6014c2488ee301d603bc7c38f5ca45b12bc25c922ca4af01cc95b41478316051a534c4dd14d13f6607b860b09223b8c02b9167031649e48a4850106163f62929c0770a2e050a923c5cb0e0948b68da922d23a541762fb905ca463145c8a2522787321b0636082caa43b011c20e4b7588a62dd290cc6a3259946de2fb804d0845463e10e8398a2d718c410e4c3d8d1230f2878c0fb09a941be2e585bb0e094176026842080a71244771805301d63d727e2c5110a1a1592029d0e909223b8c228905d09223b8c028805500a6414c92b8fc4a0bb1244771916121d2463c84385df236e41bc87190f10bf61244771868f01ca187c7e2885510a601cc3e58683035206f410f82cd109a40440a7905d2192478c0fb916aa31f1244771918f202248647e2814f01c643240fe90b0a433463c808906f21c601cc8ec905d89223b8c0a4905ca31f01148c751f384ce4b3a8dbc4911dc6009c016802b210e40448c7c4911dc603940778fc5216205d412191f0a2d70974967909aa0df41bc8b3cfc509220394771516181de42c2837c4911dc6016487890e920ce177c0779087216207f483790c8a0cf17ec347849720cd4576037925ca28f012c97350658bd241928a1c6052431436e2809144a1030b5484050838bd646d2840c5e9037941f62f592d8a0ef0afc19b507580de4932839c175016141be04684911dc605340a790532022062c0218175256541760c5905290e709744394f918b4a069a248d06f0922438c036845724c9124624885ff21d112468748491216241747c8806b00ce426c7e292970d06214c8384f91a0de00ec043905d20de1244858843d08b2436c8388f9110a6426c34180650926076494d8fc49033206404350718d4a111430f506f9eba124407690b0a0d310fc2495067a552474282cd1b5225a187a7c8c44b092242c43528eeb1eba4b3442991b120b23e448e85065806208948d7506180c20c4494f505f8a2e4b9282ec5dd0bb6436c90990f2a0b71a8c30e4f9180be3e4282cc49121621a942ff84991f233f147c881f5210d408e4198804a04316e421b501990421e440de4f8b80ca182c90c4f8982ea0682795c03f010d21ee90d842c89233e2c10190c910f6124480881ff21d2421c30091a70bbe406243dc43d21d2111422590e325ea436a248c49121c601b422b926a892312447e2805f03f2426c43d926b040601a40ff90c920a643a484385df088a0c44795487b88b2436c87484911f8a017c2ff843d0932474441288290fb61f2c2ee820303fe4324694923d210e0d1401c81bc892343a443d90db089621ec86d90e9204212447c4487b88b221ea810c6011f153e26033808703f243a484d8f8920423d7400d806708ae438c80d8f63102d40867c48f5d03fe421c01885df0406432480d88210f22469c0de9011059a0b5487984fb023d40663e588550e8218827c9c01b023d3e2601d808d1f1207e40ff909b210e18047c990db08963e427c9c06724fa177c30080670c3e214c7b190e308aa021a7c8c0390bbe187c42a91350f9646d48d78467043e482a7c5c1f921353e26033868f0d4a43c47c3d0b10aa309cc926449180763d743508eea84bf180412f448b891615442484f858d063d8c91e801b248d3e0e305806504c6125c4394f638c160194341925303b13ca613e8f258c224532775d2d7203534b61ed833690ef) (ReplayFast.packedGroup 6 0x3946724873a65a44ac0388dcb2656379c0b1887304e6035a439ce250c160194895806719ca111c0b18e3d092e21cc06b532d9bda34749958de724b6059c0b1807305420342995d1751bda34741c98381051a4c4e129925b8ac605842aa8167016e02c40238486a2eb37b468e856302ca15540b3804522ea37b468e925b1a924c4c0738de6a62701140b081672625496e6f68d1d008a05840b3925b1bce4c4e12180b0a4b7019c0778ce4a47303946a45175a2ea121c8ee4ded9bda03ac6724ded81c237b46a44eeb88963baa8dec4451c61385603980da91af111c46b4df18bb2187a6f6c0672255375e6a284451a8136ce6d9849b093238a26dcc80d07d133d63f08810997b33d407080e5197933d666080eb19e936ce2b185590aaa157c6a584971a81091e0b28161048d36060b08d5f82c6067a68cc7490ecd34160b08163034106fe68281bf1a3203bc65e4d1981da06fa682c1bf01be019c07380ed19e906fe06f8d05037e038469941bf80ce06fa68ac3e71239344608691bc9a17115492b4d0182ca059c1ff80410049037e06f912b1a02039c67a4d0181da037a67bc393071233da0d1c16102c6068a67ec6e10ecd33de14180da95e30d641814ae780924c4a4e7ccdd088233624e6c45108963362479c60f0cf923b62e5866e91bb016421648db8c52472206fcde301be236c46e845119a52376020844b1bb5236e6f180df116e009c682856302c2155446d8041007e00f46ed8da71abe122480d847110421e440de8107010a282246dc1bf1a0922de2ee85df1bb601346d340df9bc6341406f839302ca0e040b388b7004a06bc0d885c10b9e09446d38db90062177c30088db11ba23b430f88550f9606f447991bb037d23ce27c84f71abe0b646f648ed835e369c2e0889107020e3c21e8451088a10846698ddf09f213dc92a84391abe0c1c6f68df10a4a0b64398890491bb1a846f148db9a0a158c2aa8ddb0912112c77586890cd522de6f18d0507fe10046ed8ddf0d42406c89a88550bfe112c96648b58dde1d9a448c16502ce496a0ddc5c30cdd037e44880df1a0a06ec6ed8041037f03ac66941bb81be34146f388910bc611d40dd822d1b4e00fc6698027037e46d440b86830092357c01f8cd302ca058c0a4814f1b02375c902813f03e60c2c28b8db9247a377a0dfc44f1bc506ee2aa8563080e123c06f8d051bce11d444883810726095c0dd803f0092334c6af81bf029e375a0dfc1bf1abe0bcc45b8abe837f357c20385550abe37b427f88b4837715542b18407091e037c6828de708ea178c448802707020e4c12b8da7037e013c10681bb05ea1dac5788dec837711d42f18161023a135c20888210f2206ea0dfcda702c2273c013803d1abe041c0b081bf0f9e45bc46d8410913b27340508ae681bf227468e912b01be352246dc109139d227644880ef01da009c65e8041007e344444e8cfd1a3206a43e7916f10cd236623a844f2369235e21e845124ae388245bc161020e273a45ac4dd15d5227644e932b1a39227611282291b65036e0b3816301b522461c0839304ae158c0b2855502ce058c4488de71a0a22746d3822d116e123c1ff80250362172445a8db91a2a06ec6ef87c90c16019434181d904ba036c46d80cb1a6522de6d3822d08e6235a44ecd051bce0e041c982570ac605940b0855502ce06bc8ba8025091e376c23a88d9013e2272448c89107020e4c12b8cf702ca059c45b8227045233f40d780250452059c0b2822719fa45d42aa8563091e34041c9838922560a0467a88dd04c2190c47648dd9a020e4c1c083890aaa0a0467a8261226e23ca45bc3810726095c67b88911a1615542b1848f225622da46bc16502ce235c46c802491ab11cc99648b7872605941c4816702c60a0446a88b7004a236c45a8e1511ad22de0b188dd11b222dc70ac0cb1a7a11d467a4d0b87020e4c12b856302ca15540b383ff004a236c24684a511ad22460b281671a3a342c01281af1b66089468e83810726095c2b185551122123446b489182c202844484d15886e11541034d0b87020e4c12b8cf71a3a38c46e584011c4a0ffc70a8d0b22de406a685c0650c16059c0b187d9252e076491c8d4899ef158c0b2855502ce06c401283ff091e33dc68e8d0b1b6607d40748ce49a1705841128d1499ef15542b183ff091e33dc2aa856307fe123c11388d91a164cb62378d109a1705841138d0a99ef10041ff816119ee08a468ac8d91a1702844494cf782ca05846888d1519fa178c0f981f51a1632f468c802f089e1a6c2ff861f10aa44d495084d7029e046c67b48d582ca059c46a88d300494cae1138cfca65304ac0c248358b0e0ef441a5327814a05c2992c6490caa1752991c3c30b1e4bf489b86e126194c860f08618a63f1ff4407531d8eae18bc2b2531b836606c414053198ade414a98bc1330272009298ac1e5040d4c4e17e8468a6230864143530f87fe100c243530d8ca6191c2ea530b8dd21bec2ea53098b8a16e438253078ade4c121b7c5f3228e108411cc0ad02fd08ce11c836f04654c161d5809f02e14c0e2c486ef25f94c060f18338a37b15cc36a875f237a4bea97fc62b08c94bf61e18766a5f7131427152b38b1e4aca2a4c39f051e4bea234c5f503a10a262a4846909c10a16144838705094bee1088234a5f3077419c52f78b02)))) (q (q (ReplayFast.packedGroup 6 0x322a841c09b01e141f60e0820ca0e30ee415281cd0426094a834c3bb1471419e4cf899b051a0a543558b5120a719e433d85d4a03312f49164df1887e13d2328c4450ca1150e3008df08513150c1444221874a08827c7c44520cd34a62208d2895e31bdc578436f8be60dba699c2a51a651e462ed87908d0317a43404d1187523442794c59b2651390e1d390529c530ee48744e2580de49e2710c05723e53866018907c864303f41904751808e48920afc05d247503d60af80f4857b06b415e46bb8ea21aea3c6c1ad0f1938561d58dc699e30ef46784cdd875e3372706c039210537f60328e4294d300dc5344de3875a4b0a6efc5191f1d2dd60258b749bb710048ff460780c6181a540c5f1150113f62f984fc9baf0edc97b4dcf8b1e4bf2432c07910c9372e02691f69b8f15e49934dc18af21ecc9934dafa2e2208c1284da783c6019c1034af1857e045c5784d958ae604241d7816e9acf07748f74d518e2e1c6c9924d45873e0a641f4436f883616341b74d418aea4c12666c579199934f669985d50eaa0b0c8814d3383c219ec8924d2fa336061a695c59b0256061a692c3d91e5133de22f85710a9d33c6378876499d30e341be81c104a533762bd817099b301c48f04cd38cca1da2667c5a5034933360508170998b0704157820c99830c341344a81808a093c0e8447f88f211fc2b249cf80ae4b3a27ec04b09f927360349176928704ac0968a74918705940b38dae9123145439247918bfa1cc4310468185b206f2328c06520cd13660fe8302892713640ec425f8622076a0d4c5eb118501460d4805100da115c34041a980a210040d4882902c206fc6698493087a114c6708cd90d4a177412f932b004e010c0228cc5199a389467685ed0ca22154949861f19d217f431491c90d7a33c2328d1350f9646ac6e58e3084bf114c66c8ce119a61a9421e8ccf0c02097c9668cc110a601cc34186510c1e38548a2825d0a2e07640308cc88ca301cc67b4493892606a40df8829104627346704493835233840d48829037e208c66c8cd300a21a9424985dd00121e4442a92930c3e33a42fe92bd0a2a33c2249c1bf080220a4995894280a322440d48651092620a40df8823139e33642ee8cdd0bfe334c838885510a646c402887918f9644d42ee8027008601149508cc5116e3332028c1a9037e20a43c8805123a212646608071128737f41034791928612643c88cc0912319444488680928705940b38943128a0092448c4930ca2019c4488a8101ce3502540c651092622441c4806b0726019c14085590ac601a441485550abe2a046978d25088a3e0c4208d4b1aa218a459ac60d0d0d2a06328849301ce22461c4806b0726019c14081631bbe34cc2228499166a030454044939c4206a46708de30ca21a04033849301ce375a340d26501bd194621e8e191ace116434086511bc63884249912b01ce3512249c06b00ce371c2498d448d03002401d80de8ca31944414816102ce365471446519c5210f4414839302c215641c4855f02ce02c4059821f08ce19444488d2b00a201ac03380691b9e0a04340851f0116177c4618e0d1b82124c69e4d2b82c2059c05984670162087c6d385dd118644ac6954da7a25644c2448cda71bb600e4448460380ca180a6b3c829037e359c22d4e2594d20b6480c4e199c3206fc414845b008e389270cce191c53020c06f4e19905200ec7124dcf9b9e20a40b081670162093c8ac4dcf8ac615642aa855f1b9e386471490691a95456669591311c621f24341914301ce34ba898c0e71a7934ae0738d2a9c6300e42f591ae9c4b05840b380b11c2319740594dfd82c2059c6ca4ded80e24762448c82902c2059c05980b108ce087c1278da70bd622426e5c467043e02da0d4c07d105206fc0d4843d104627340d481bf105210f4411844d1c2136be0d78045004906a60d480ef1bc5359e023848323b922de08681bc8f23058c8ec41a98352002407780e522b106a63c881bf1ace20a40b0816701de02c40d49131116d359e8ee81be8f231e4420081bf00fa20a4013802f005a00ac9958d6708a6208a6b3cdaf1ace17c412781d105e2082a3c8c1bf01de1e426cac24f01611e463c88dde916f119c24191ab1bb506a6414821f049e06a46d3479180b220a40b081671b2a20a40b08167116e02cc05884670906087c1278ddb2356369c4108791035122de2ff8161008e011445b8ddb1b4e372c05b821f03521f243e791b122de47446f3c4a52369372e0238ddb116e17fc23391b5102e13d48d892cd095e47426cac027005e00b46ed8da70906093c05c4d49801244aa5d8c68323622ec491e4d1d8bba46d2680c25d0d0d091e02582468f1f1e3c93f46818c1a1a02672c03d0235230e01c8891a10620843c891ae90e70e4c1c0816102ce02cc05b804504a520a60b281671bda34744398d491bce0ffc02388911c4a126441488c3004a46f44a148c39c6233940348d9500d6372c8ba88731a9222447128499088a4bc41018dfc905333946f3882901063402414c43d10e635244488e250932017c71885ff23a220a43ed81630362230c6e580c103b145d66f68d1d22ea0e4c1c093129123379c6f68d1d008e339422a806d112210da672cce510e648e2995c16502ce06c403c80249c7b00ec0594de78aaa158c24388731a9237b468e91dd0076) (ReplayFast.packedGroup 6 0x4dde9b28c1726ee0ee41fa538d9cd203ac776538b9cd2038472a538982520d2c9c3cf9d109240ba9b1c1c1077200f401d9362a70b0e642b08098a70715ec6ca810926f54e0600580d0a6ff13542b2537d99ba1e7c078537ba1e64bea0a8c3af02a24402173c2e707314de60c58098a6ef0ab41579194a6eb01a40a1537390621ea29b8c00d02853e2617f8f89221d4dbe21e8620a3c30834102806b23c13c960358f24a6db00f4182536587c24d929b5c1e50669496609b9258a6cb4d948ca50718cae41c29b4c0ab04a14d9e38e813b066d4d9665682af0382069c1dc82cd02fa47741b29337041a01ac04380ab007a4d8e887838d05fd220e2c48882994b12ac63b4ca3994632923e6c7cd0db94d861608300a6bf0e34183535d877a4d2a9adc7b302d54d6633986a8a6af1bc46e753278dea4c9a9aac65d04a94d4e6a28cf599ea15229a8c65b25654d3e8858120a69b1dec6534ca599521dec652534b8cb21da29a4c3a119994d1e0ee8334a68b0f2c7015343836a4a8a9a0c38505fd4cfe32e91dea67b1d5c10b8398839b0ee40e686f506014cee31e82110461496e057925aa6732ae43f189d6a66f0abc0e08204a66b0adc3ff533387a20622969c0cf25a53046608876d182508e608a8238a6630814035820c8fd703041e887eaa65f027c3f1932d8a924cae3f087b6a653478c0048728a64f072418253138dfe0c0a97ec111022a009297bc413091547a61dd91e8a5e304b40aa5275808649d296cc1c106093e061c6837f07263e02969c0cd00492f465e8812b14e14b3e16186c88f1f1e3c53452c38aee15ec50a52a38582009293fc6f50e95440e1dc9103222e0b0c2ea5279a3420f4496c525b8b1a05fa91dc46108c6087291cc5550ac6496c2464f81a22e3e041cc522d852a0a6455c52258382081a8ffc2c3073147de5138ccd189533a61dc8ce8a3e743ec1f451af808e108a898c01b0285441636185d4a1ef104c243506981260872701c0c30b3a0622674c25305c70b8c1cc4ca38ee21dd46514883822e05fa318c6430c611fae2cd81888f330efc05782568b230304094818282fb05f45ce4377836e08120bec3770aaa154c6568c170746267c4cd8771232a32ac1b2817d0c6a1e6458582990fd61d2c298852b1916326c4418e03068e2f8415f8d510e2e41a462d859116a2028c1dd8211046a0c043ee85f10f7a37ec695862d155a221e1ed839891071d2c4cf899b07920f1c5a8888317c11fae65685530aaa1e64585863507461bd48748885110e1f8487b87e31472163462d866f014618a42a486b105522d423ccc6350746267c4cd864b0cae4414674874b0a561c2c6fd8c9b17c21e641a38b51052a1faa674c6350746267c4cd86e521d24a6c444881319d20fa41a38be1055e07040f2820499d30a3414a8b51038246ba0beccad06ee465460b877119560d940d38cab0b1a0eec62d8ce91616190c051913102fa0d1c5f082bf02f20c0a0bec17d1e8d44c61d186f50dca43a4898888516a21f842a44ce9877605e415781c119d20bfa882c3c9078e2d448828be086ef32b460b837723bb1dc465551bd825e166c0c351af83c208128bac1c904191f8e2bd93048f2b17546fd81eb06690dde6568c17133e266c8ca836506ee1e541e483c716a22f843f1874b11071c5c83447e3933e266c37290688f2b14c4645852b1936131431a899f13361e54585829911061d2c701834717c20afc38b8d5118b6028c8348b510a921f743f187bd21ee34ac6ca8aad1472058c1ed83bb060217c46fd90838eae18b41cc50698552077410285f120a61ac2701c70b05320e8c1f4880b101a203c3fd87a30fbe1eac6ca8a390776380c5f0812d02aa420c18e4e038c6a267c4cd82bf1aa20c0462d81b7014608ca441c57307461b2c8748883110a221c44488330fc243dc40984e31b2a0fa40828a39068e0eec5f0817f057e026c17f81b704651e5631a83a3133e266c32586570f2a1d2c385879916a20a546fd8be1068e1fae1f4880b0ff61faa6fdc7170e3617523f5c12d063a0adc7144799933e266c1528051054a38a41c28d3c8f2b0ee426285730c6a0e8c36590e910fa220c44387fb106643dc2718d95020a28e40bf824f04920bfc15b82bf17c20d1c09692d3063518c6051823486ef305c1bb83c90fce2d421bbc3650f2a14ac64d85311916305c3f5870b0746456458582990c621c5c5f0812d068e0fa46fd880b06ee1e62318cc1706ca1e5429587eb0c6216e439582bf03924a8c18047e785521aca318c52b1936456458582990a62322c26287eb0e16267c4cd913116a208446fd834717c21c6c2ea8e030eb620a43548757057e1314339863118ee0314135919d0fce2ab43d183db1b2a41a41cc4e03a2ea1aa26fdc5730e9e0e8c1f4880d0f461f7c6ca8a390776380c3ad8dfb04621e6c8cdc1b7056e0c02701c8311c064bec3cd9083820a0adc18147958f2a305a833c26b0fca202a3f5c74b0f2b1b2c37b86f50dca14ac6458c9b22622d441e483a322622d442b9906722b22c2c10886a90ce631dc062826b0fce1fac3f487a310621e544088d9525f60fa451c8105029e0eec841817ea2eb08442b986730c5e31dc062826b0fce20c443f84df1bc6101c2438c5a9a5b0afc6965159855e1aca898c99f133644ae82986a8a1d31b2c37b875f0ae6)) (q (ReplayFast.packedGroup 6 0x4762755c5f10cd133060f08284994b2efc0d34795857e1bd4372879499471d5c9204c158b8619a2608c137026200925dfc17d0762454a582c3cf1c052ae655c8f4b0e7e3d6a55cc7330e623d12443c75523fd22161de92a8900f328c6088c148127024c8b544c1900e13023e2c7c5195905f655c81a5110e22140b09365077a1d4c0be8b05057e0f6c5df839898574e2c072938c977f163c1de92b31b9e2efc9d14b0596a24f049e48ab9110e22142c783bd02fa0cfc9598dcf0c6a0bd40bf809b26a6305a55cc36102f926560848efe847316341dd8238910f32b44428887032e1f141b2817c910f05f41b081a4910b4a340be41838f7a1f940c182690246074c19948838f8221f63d58154908b0f6c9b345e58dee47a22a4c2ff0bea0c0a118c4a5096630aa0bed365046217941dd817d2566373c31a86f1182e2d445858cab07920d4c6a2880d0fbe15240518c5b26964d323eec18f10c51f168ee8c1682fb08c4166817d194a30ea320c3db24b118b615f888686ef48b44228b2e8577084493c42318bca065c556936516a20aec58282310bca373c37486f1256617b42c788350ea60eec0cb816116160ddc88b8641057e39045df862d043a05fc009801f0baa07949ca83350e3e47b2320d3bd042203048a587c30fd209ac3498ca686ef03041e98cab17c20fb49c442bb8bca0eec0cb8b510462373c378936526962c2c9e18aad07a6084414893bd256603048a587bf0f861f7c3f4826903a60fb406082910c6a0ddc9c482bb17750dde31a8c570577028c1bb8232846332b42f28197155a17941dd819704620aec5a893bd26ca2c2c1088291075a1d3c0ae87c507ea329c32087bf0fbe1e6c8cd933a8c8303048a58183057e048c18081f127290aee2f28197155a4d942f2819704622c2c5a887dd195a4ef49b28b0b0d9617941dd8161057619043df887f194e0eb431e90e9232d19061d680c104220a440c48183194e14fc091863d272a1d7c0e992f310f90aee58583ad0e9e03049de8211052205748a58be10f7e1f0c0948ab90f361fa415b81ad057619042f690830cd119061488211277a09ac13486050c8221247d6863d194d190681d863d0c8218e48cb8995103e1cb481c88550c391f7665687c5832e4ef41e9914b01820844148815d0e9e0eb45f0812915720fb49c343798f8a0de2118c5e5032e2ab44418635278217943ee83bb19820acc1fa8385078a0f4c18081b716a208448a587bf0fbe08c41d68cac910717940cb91f715591f762f28197155a17941dd819716a24d9475586352782084414893bd0d9603043ee809b0146220c15983f507a6452c3df87c310fe1fa413481d3110a16340bf8ae7040922166258c590ae60eb43af47dd8182084414893bd195a0eb411a87dd0fc21ef444281890a7e1d7a9ebc205041a01ac8a65335a4760e628fbc2b316a203049e08211198217941dd8197277a0fd41e9914b0f861fa413586730d5d452e2c88be0998333045a84eab85661aca660d36505222c2a5a5ceab01e117962f28a3895bb0fd41eb81a0908b0a541488adc8bcb4d945a58845077a179441a87650ece18d42c5914b16152d2e6608b4b108a0ef42f287670b1612e459c4cc1908a0ef42f288350eca4d2c31a8cc12782452e1d5809f052208448fb9101a65608d2660c845077a4d2c59c84a5167921164228a3897b704ec9ca4845908a069a51bc06f027921165a883b10bca4d948a58b05108a0afc1808303036e04145ed8b09146e0eac6604bdb960a0ebc88087b70fc22c2c04f8211045d21165a8914b076217949e08cad0422027c1d59365160a056c3a787e30f621edc3f0822f108a06dc5ed8301079a4cd2660c211198205aa9eac04723e14f3e3958519278b168c0ca49d7a69a305a2f2c1a71472275c37e86cb26ca0b345a893cf16164f1404f83ab04220a443db87b50f421f8441980f1046a08bc01680810bca06f43e7916f27a6322c9e8c57527a14f4e2378e0ca7a3042427453cf818a31da9e6c7b527971eac0a949d7947232b44eb914b2782027c1089365160a1f8c3db87e1108a329a8a5c2b303420f5c8a549d783420f5c1d886cb26ca4f0c4eb53c9879a2f8293cc67524f14f1e31a8768a78b350464553c385660fd28fbc3ab1a8247da9e0d36516154ce630a8722960b0a5c1488b0499834cac1174ab98f7e1f0c3cd87e91981275e5a789d715722d2c99c857b075e18f49c7c7bb271d4efe04f937ca77b0f4455653bb8bda1aa251bcb09013e28da9dcc0eb1cd54d969b293b92776373a998c0a704924cc401253bba6ca4ef437893bb269b4d3465553bd9f12305a9ddd36526a24ee67c481a6a76f18543a553b58e1a4ece2628d2f8b3634ba9d8c2130542094a9d7cf5d02b14e9e2ba93a6a75b4acc0d353ab9b9e069a9d4c57507424e9e084816ea74b019c03582809f130ee4156836107ea07041b082ad07720e141c383d71f11404632d901107e94e8e17a817ea743042497d539f87aa0a8c1fa539b8b8e173433e5399814205b2666c3af19994e469c887c0a6ef0ebc8804f979f2e0c547b85365a6ca305c9bb83eb26ee4e641eb8387070a0ee49cd539d899e1c5437292cea73707047c4539987da4dda9cbc36107e94e5615f8332a72702040ab53918f56055a9bbd365182e0d849bb538f91121d7a708ce1104a1) (q (ReplayFast.packedGroup 6 0x450410542c385861332316c1630c5951660d98252a8af17c433754558c6a0142a29c617264951468b8841b0f1617cc18252178bda485c337544f87a60f548a0544d9cae03b4758544985825122476c5bd11d9512e3298659084551261c882c326fd511e1dd934306060c040d792fc937306bc0d8820891a702844dc404f838e013a375c299052a234a0ddc5b90375133637584cc89e7002c00480d089db13cc27648d591aa20a28d7c5ef083526fe2f791ae85db028c04f89be85c70bb417154458be61bfaa21c4392883171426a543f80de01c49ca49cb8142272aa1ec3bb02c24a8e88b92a307314c4e2e285b90dfd4bce18186bd233f15249895131802644c26e3c58725e51fee052863f1b8d0db62c3919f0ecd0c760aa87a70f521fec3d1831d06da4e9aa15c12b110634aa9c6c6d327190c7e1cc831f05014d3e0b0934ea72304ac9c8531f876a4c7a9a7c58f269d32262fa8700973750ac6448b9aa8571b44a15538180ce4e04043543b8be2074251bd42f146d50e61a18f74a64f0d94993536983864da2a1bc43d240d50d61958368902b0f1c40a54338076477a963c00b258d50c6005800901a550be00d801501a1441688591050ac950b633086ed0ec945861e791609fb30e9c2ba8fd8a4b70efc92d53bd820e4ef2a15c6cf171d50a638e813ea84f0edc9c7c3d3271d509615c938ca8470edc45a5421873a0b7aa0fc39d073e2b0aa0ec2c527fd4a1e0d5928703ad506e58c8341164550660238728a05340a4a005417899e1592a0ac7150e324a6aa09cbd124c946e630991b8a82320e4282540f807e46b2a06c10d25f54e762dc939ca8170f3c5f0540984220e943cd54078cba1e62a02c2051e4a1ac2a01c07d02ad50061d4875e86f30ae41bc53d78b7217c49eb521f8b8a487a9ffc35f1acd329e65384af18ed4ff63f982dea7f70d0c16f4f9380163e4a9fcc46904114fde055817ea45f447c9174cfd878233f281dc01d002e40ea9fac3c107314fce1af8334a7e3071412a4815868220529f7c5f30e094fb612886290be2199a9c6c3a727194fae2f98e40a71b4e348ee53e9a4861faa9f3c01d002e03429f2c09508c94f8e00d801501a94f8636992fa99131b4c644512fa25e390a8ffc3a723ba44bc8ff53df8d8e134416553dd858e0cd216ec2b905b94f6e15081dd07b244929ecc4d30d914f3e2988086a7931d541648398a787006c00680b2a783006c05953bd821a289a669c3c119a54e8e0d781b104094e762dd8686a71f0d741fa48b58b0e22d29c6c10f22954e2e15683b326754e261628336a70f19643b15385878e2f829b8c01d001e02c29a6c58b26994a76102929d04154d9e1ea82a726cb0d9c1fa5353876e1d9a9a6c65f0dda1d8a99dc3d3263f0d6c1fa531b83ca0ce2979c6ef0ec54b1e00480d49b8f4b1c9958dc68fdb1af498487228f731fd43f642d18f7205aa117c2d1045d4b069608d24a5d7030c79452c1871a359a43ec87d0f694aee02192baa56b0f1c6a2409384ee024a94ec03f08d14a360ee92c125f2062c69247f7875a1d3c0ad87b90fc51eb63d687f6a4f31b2c3a5432d865a0a02371c2c70dc6133292cc6350d6549060838150a45b041c0b5418387a2060a8f4cf35109a3fa240ad1e9102947fe08792eaa3ef15ec72151e9a63e0fa28eec3a70aea043c0b751bd879e46f28cdc5b90e01465e01e801502314586097859b063a45840c351958556454a8a5d12f05bd33762bd83af271e3372841c01d001e02ca4ebc04500860bfa37dcbe119561c3464d44d989b20c1a0f6c0830a6905f65e89371016904569b2817d022a420c8a581a503da373c37889d683db373c37d86e9077a4acc9a5899f055205841de875307ba445c2c7930d20a607840f6828502fe482c39481c7040d45ae1cf8234a297069c841c361210544ce8ec807300ce116a874c0090235420e0be83d5022a0ef48994ca580960bfa651c30300920c025e8c013001202d25dfc3d522652a8600f801101611896341843d0c491e5621e8e0c839f33bc3ad8ce6822b04540e7817d05524652334c21901524b822e8c0b502fd073e08a82a702f9063e2f6866e822b063c3e283650229063e1b0811482f32f440968129154104566528bbf039e05f40d287950cd20afc2e883d9077605841818115022205e40ba8ca31ace062c0c78d25072a442a651c02525a608649c247958cd2267c15f83bb07b2058465187950f8919a61ec81b12636062c9ca45d1826e4a720e7c1cf177e465213ac5ed0cd1073e13a8bbf229632942e8916b0f8a05f40d282c321d205f433d82c1058606d482981cf25a6420a0e7c115039e0c128b5c5d1177e069413a82c1071a06d48a58ca502fa0a1c8b5899f25a545ae08a81c7060917465df87c502fa09d416186f522d509d65df87c522962efc652817d034a465c8cd82750ba243a62df90e884eb2efc65281a52296465c1dd8303233605f408881150bca058418081af25a619ec13a85bd21074f3c93f42758cf60c040d78ca30baa4e74443821904ea14d48418024a337267c1dd8301035e0c0c088811502fa4b4c988828503be00928cbc17d0dea1b948b5c6b121d3266c4cf905283db43a408a811125a64c4414281ed0049452e5df92b502f943a60d981b10505420e041820a9bdb0a1c6f68282a077034c98d4fad80ce) (ReplayFast.packedGroup 6 0x21246a5501b8a0210b44248d429a070c2c1008d031f07212469d4d03902e1a0c8ea88491aa5273600081f503fe080440b88eb23620e2c1c88f831b8a10b42808d0320360cd44e6501b8eae0e541c5860d23221a1a681d4a3230e34c24e6c1f5139a357410081ff102e23ac33f8855226a00fc898940f08b2370c01b901b10ce34746818dcd08ce093c05a51078a2e3b8a132c391071607d41009255066a10043ab8755035e391c2ea8dc30bea374c5348d5d0a2e2732000c26524aa09940fa81ff0402205c47586830eae0004032910722d2481c1318b351c55481e0eb830b109145a61ca87550716097414181d70c1a342e18585190e5500060fa820104ca00040ff881711d619fc42a9135072a0e2c68582830c1a391c6e18d1d0c1a391c6e18dc500be34c403487570eaa06bc0c591d901a619f4681801f20a611d42f88dcc9a17371402f91691a6109960fa81ff0402205c475868304ca342c8838dc500be34c2883d29700ca350a685c3910716342a132c26520bf0e441c581f50402342e19a87d084cb09940fa81ff0402205c475868320be4a5c6a983131a7509961c581f5040200040ff881711d61a0c3ab83951a160a048838265252e098c86d8d4c84cb1d5c698826521b63742883c1d720bf039c6984d0b88020e441c581f504020cd40ff881711d619fc42a91350d061d5c1ca8755035e417c0eb88490506183c68585d51b8617c44338dcca1b7183c343505f84ba0e441c581f504020cd442448eb8d0636ec6ec84951b0a23ac6f98313247a37847c1c45720bd23ae3418dd9092a361434192550a3237846fe923d04ba0c2c9108deb0c063e1469b4817840207fc0fa8753102e214c4758de51b763764300906b1bde17d47c18df324261d0c6ee913d0bba135c95084fb006e35827c1c60120d637bc39c86210bba484c6ee4b218d1e37843078dea91d7214c10081f507160e4433f8df91b922c84711806511d61c2c420831323aa0cd46c992070fb2209c8e785010282062c24c8d4691d707d40ff820110a619fc6e48b211c46182c03281af1c76436c0ec87d9104e473c2808f830c1a391c88388ea9f0737247c18e3491d71d5c3aa838b07221cac2ea83331bf20e541c1838b07ea0f9c4759191a30e0a02883c1f50402214c33f8e131b92205c5908e230c16019486d81d90fb2209c8e785011c7600fc3aa838b072216e42fa81c90e421cac71b833314d201a46b780f7279e047a86dce3b03ea37243ab825d04c62cd471a4e478eae1d540d783ff0bee1752590cb2124aa38ea590c1f503fe08047238e1307ee10046e48df90eae1d541c58391035e1c2c3048313066a2c842ea85d70be217d47198e370e661adc80e8e351a023724189860900da075c3eb882d21b61c4280ec2630c4e4a1a590cdc906260e541c5860f050638d413184571641391e2008dc91bf21d5c1ca85610eaa0e5c2ab838b0aa60e440d785f708aa46e42ea8e3b066a183c18982831c6a098c590467f8eae15843aa83970aae154c0d7867f0802391c2fb91b90baa17e4a56906b203a1ce49098e489c8f1d5c7238dbf1bea180494992cd1c021a244794e4788021d5c2b08755072e155c2a981af220e46e42ea85f90c1e391c70d8e1f0e724642723c5dd2526188439c8e46a20f17c42fa92770c0237346e9869b220d49de944906b1c7d19fe3ab94a5295230f433f825d295e52c46e194ab259a183493b54b1a962486470754b18eaa01946fe87d9104e473c28092190d46188c428872d2162387aa57cc3d243237d233fcc3d0cfe37d4a5792cc987b17fc3008dc48cff1d5ca58860d187a19faa58d4b12432387aa58c7390c4652be34480d8a95737146e18dd50e7247eaa54c7570eaa06bc1ff85f70baa17e430694a91b7e375439c901ca95352a403294ab295b382c90987911c0d52ae83592131c921a9442854a99bee41aca5454a5a94a37dc6e28e2b0c0a4a4c8358e0f2953484c71654a58bfe5294700906b1c8a529c9098e1aa94f1d048fd54a58bfe464434892930c3e176ca5287411be952967c192131ba5528e8d88683252e37449388dc4a943388c709844319c54f4e2ee85db1c3913069e9846f0981527e42e9296a93b0d8c8ca51fb8bba11048fd549b8c22081aa4cc6010c411e3e16b878e89271804249432d871a0cb2a4bc10910fa4e9a15dc0cb05754aa61de85812551525609491a30686220a2f1c02f0bc64a828e7c60b239d524e1d8946307e943a600a90e8a9230edc3b2548f8b0605fa921d3772486061aa46c6591b8d522e1db934aa91314a40d04231896e08c29ccc57927314cde1b29336a8b70e84a2d542d878250b2961c56d25852bc61dd8af08d0300d43405319874e4c629ecc2c927b1521e1c980510c6a0e0412b52478b02491a7c2c06f1f094aae1d292aa9b830eac6e052dd80ee4b72a42c3bb25fa4d0c18353c982ca4f22a41c3c9078e2ca2a29c4010362514aa40c301228e0bfaa3fc01b023551f63099272a8f70eac0b8547986f60cdaa2dc3ab28b551de0478398a8eb165c2c98aa6a8e713dc1815471879634aaa37c07523d94cce0609332a8db039c615546b87be0e62a34c0ef01da392aa33c013001202c2a32c6170ba926fe24189bea8c70e141bd8300a8c3006c00680b4a8bf03ec08d5459835e5162a2ec58f0ed5516e1d78ae2899b))))) (q (q (q (ReplayFast.packedGroup 6 0x382c4798b251bea1b345af868d1bed1b362ee8755259a1884344872d0d46446c3668dfe96bf180402b8b5e964b000466b8df911e6180402b87570ac20e5c2ab8553035e0ffc2fb91b91bee2c945afcbb110a52c96723860d1c02155c0d783ff0aa61d5c2b083970bee46e46fb800119ae37e447986010eaa1d4c5af8e07164a07041228c891bfe1cb49114b5f8bb61942592cdcb07061d4c1c88ae70e8613dc97948f3889e11246fa8df70c26391a0eac00100aa335c6df8d891bf20e0c1c8920f0d06214c0ea88f3087a113c2248df51bee23ac6e5947320b923ce3c88e0715ce05246b248d98eaa1d4c2ee844f0c421e443968c891c0d075613280551bf236fc6c4920f0d06214c3ea91350c02000466b82af048a090c6ff8d0f04be37d40ea843d089241746fb84f711e6381c700873113e907562ec8dbf1b12483c34188530e1618040ea861f11e61b363458e0084bf00a42ec88d880ab099402a825f0d9a2c924e6c4f70dfd1b36132805504be27343668bd70d461ce42fe825f24961a0c42989f516bd2f5e39c825f0d122f5c228862297af214c341924b0d99273602a826504be1b344e6805708a221425afc14d1b2d273639c85fd0d121a8c4e68dcd1afe37442ec8bd70c42214c8d8860716bd2f5e2248b5f91e637124e6c6890d461ce42fe805723aa1a0c429814d1b32365c911844911e6363a351c7570ea61a8a479c75711e5097e0008ce319a2332c39c825f16be2094675860f19be27344204b5fa41e1a0c42980610e72180400088510c3a10f42ee85db19b633bc27b905c904b1d5c3a986890d16339c351c2451d55097e907868310a6180400087570eaa06bc7238cdb0bba47ec30e8cdf0d1210042ea85f119ce1a2c33e8cea80ab0e441c5833300021d5402a825f19e61a36309868c84bf1b3412f86130d45097e02b84010eae1d540d78e470baa175c2fa8825164a1a346d18e490e7e097a592c14d1b2520963aa88250d1a38ea412c755089e387c346c5150e5501561c8838b066600043468e4700aa52844128449089e383a412c001139a337a02ac0550eaa20945928ce319a233cc66d83110e46177439681da964b0534412c7551b26368c6c78d8b187a1cac39185010e5a10b490d91fa8d1b00043468cd10d9b05346bf468d80021a343068cf30d4705346d1468d800201541c8838b0666186434683111996364c6c78d9908921a8c39286cd10a646c424b92d08d47363c22485b90bf21d543a985010e3210b44128827226a216c8358d9d0dfe13dc26b8d8b0bba4922346c5f900024a7c3ec88270d1a14043518001085a10f44e684491b2652840a58b1fa0ba13e46b749cd887a00046718ccb0882052c66d8cc709f24172346c68d139927d62ec868b0c39273600086a39b1e053466f468d8e4a1cb42fc929f0d06214c00086cd0d1a1a24351814d102f111467146a38002188c35146cd8e5a332c6c98d990892462a346c68d029a33aa346cbe30d1a1a8e0a68ce284cb0004105426186261cdc5f341d59b7e36246fb88411c1500060fa81ff040200040ea826504c210f492a86a320ba13e42228df7139a363a351cc3d07220e2c19986a30882362c6e18df51bba1254188868310a61b3440b874327a6416a40bcddd1b860e543aa838b22360a0c70d826316491b363aa87530e5a1cfc3918e1d0b721bfc0a584fb1ad11a8e61e839107160ccc3aa87531bee37846e28d8f1c1e12542ee868310a6052c6b686a30c3a1cb439f87231c5a16e427d86fe84c309940ea8001087a08040fa881704c2155c2ae851f007e0e0c1c885f720ba107c90984d709f20c0c0e8925b0d9a382c6d1814b1aed1b361c1839106060e2c19986cd1b7e36246fb8d650632140c5af810713e91b3661e86cd1afe37146ae8dd3062a140c16b8b5e8d9b1ce418986cd1b3a355c6c785db05ae1adc437923c8d9b1ce424a87d7105a1b3428189cd829635b2366c3130ea6052c5eb8b5f0e221b346ba48eb8bee2dd2130c4450896383a0eac00103aa07fc6f282011bf20f9c0fa8dc9040237e46c9831107160e540ff803f000210f41c88333107a0a046f28d4704c20e0c1fa8b1e902f0004036843d1e5519fe3ab90da84cb00040eac43d281d0006000826503aa388a132c001102e1a0c1008df903ea37240ff8de504ca364c8d880650c1637f491e91cf2286057c12e830b1a0614049108e3483ab000440b8683040237e40fa8dc903fe37941328d930eaa19fc6a3826100ba057c0ea91d50bf20c2c80d8e3a8cff07d40ff82010002379440b86831bf237241328d932326417a132c75700c2418418891430bf207546808e348003205c8d88683040207fc0fa838b072223ac000833304ca4a5c300867f1b12349c4e68da3062648f40eb8d8f04c6115c92b8d98939b49546c780651bfa473c8a1825d0a0248846cc467f8c021d5c0309061241e07648a18e011c16097459a426583ea0e441c5820100020ccc40b91b10eaa35fc1328c3d1b8a018c303842d23a23754280872b0c1a125c6e84265807e01b422b8086800307d40ff8201102e23ac33f8855226a00042fc860104ca30f2000c1f503fe080440b88eb0d061d5400089cd252e076494f825d0616340c6a591698c26406e28e872a9a9746c43419143253e0c2c0ec825d252e15843aa85570aa6157480d872b0c1a) (ReplayFast.packedGroup 6 0x99468d80dd1a8e062c24ed1831c490c360a78b1e84cb38d471182651a8e111c3014265808a06bc037808d004a30448c14261811237240ea838b07220cd41308e3a84bf46948e741db8112000467140f587ea3452044c1d500aa00041c58391041609940ed8cd119b618042ee808919be03d402e8cc323260cd467987390626097ca4c861d087a209492b8cea84bf1804429868303ae097428b855081eb00040448cdf0c021d5407a88530d06475494f8cf3061645a207ac0010112337c03b85dd0c02145c07a8cf30e72212c30e843d104a4af467540f58eaa184c9418721087a1cb431040898002529c2ee844100ca212c67983f70c0206ac65b81230e9a2154429885b226a1a0c8d881d9253e10b4968825d06160c342808599244233ac301849d0cee330c40f806f249a3d8c2648cbf011200cc00392a1236a15c467b880501ea29a435d41db84ca000410581d500aa189c0ed80590892097c01785dd23f634a442a91351bcd097e22480590bfe370c12f8e1f0bb2150c31145d9889201642ff88530d0646c40ec929f085a097418585012442386c30185511a7d097e92591c50bb1076e31382650002082c0ea8055035e097c6e1805703b6492c341885308a2176630088510a87488c34486a31c2d076e70787551c3e150c28e86132506175c395843d0616076a12fc62703aa01542ee844f0d161b3412f913510aa1884a4c8c3d2326375212fc05503aa189c34586cd089e097c2ec86dd1ba629a46ae46dd889e17743aa805703b60c2c0a791691ad9097e2ee802f089e46d4233924909ae01540ea86270d161b343ab8753009203dc36e805703b60c2c08f811b0392070433792531c4e05d412f8d168dbb03dc02487570ac20e5c2ab8553035e37146ea84012372072408f46cd889e17741c583910e1617f419a862110aa214c89a8683249637146e9807714d2357428b91768d17113c2ee87550ea617d434585fd0c42215442991350d06492492584d70db91a2e2fa844f0bba1d5c2b08755072e155c2a98753035e1a2c20085d5237217e43108855226a49242ec84d705fa1c1a345c44f0bba1d543a98dc51c5e526442a91352492135c36646278e8207522a1c7570ac20e5c2ab85531c3e383c20091b884e7090c83942658c4e1a2c22480590bee000410581d500aa1d543a982650a8609cc6e984f70dbb1c1c17e886e84e7391c3068dd50e7217e42fb804d0ac2154c2ed906b0d6e215442988692362474436e8423093234c4139806f249a0364353848c8dbb135c27c86dd05ae35722a1c059084a391c2fb86191ba2150c6e985db1f1d21be0a78d5c8a871d543a9886e84cb1a2c3138e470bee075402a87550ea6099430685190a8621be27b86cd8e861bfa2a1ce470bf2150c36684490c0621bc83588531f0a053c691486f829e35d22a1ce470bf217dc02680f709f2108c224886f10a641ac722868f01d6150c69084831c7d21be34191b1247a474c964830b092e050c0378d4c84cb189c345844900b2109472385f90002082c0ea80550c3209943468e4920d6214c8d8842d0a024b247c28d528d1b17dc3aa875309ee1c1c17e85d9829e35da132c44900b2212c42885d90bb61a2435180d91c7e0a8457382648d17189c2fb8001041607543aa875319a2019434584f720ba1bfc21e874319e61a84428468b80ca391c0008383072233bc2ed873f0d16417426b84f9198e136416b8dcb055e0914673868d19e6475435b886e8d1b1d4c3068ceb104a1d6c5cf468b80ca10f44258cf30ca2183467546278bee0ffc00081d50eae15841cb85570716154c1c881af0c4e334466f91b9066a33cc39c83130aae17dc0d783ff0aa61d5c2b0839723722f9c3a584f708a64172313ce470002082c3a986270d16389c12281bb090603ac68b468b8c4e0754000820b07060e44475845320ba13dc26c8dcb048a0992313c0550c4e01dc59246278bb20754000820b0d16391c2fc80551b8a015c3468e2f11b22154429885f0d064a7c1858e470c1a38ac31385190e4a1d0c716875b0c8a119c8b88531236d236672385f90bb21a34717860d1c56150c4fa843d0e7e417427b8e2c8d1b1ce442e924a8d17391c34486a30d1a371471380570bb21a2c715860d1c5e212c21e905d09f2053c6b6468d9c8e183c34688eb0d9b053c6b9468d8d1623ac132c14f1ae1075602a800107160e440d78cd71b7e015c1328df51c8e1b346fb81d50c1e0cd41058df91c022364723860f1c0237e42fc80570d1a23ca592c51708a610d2221c7530e5a1cc422148f39bf2114447946cd9bf209946fa8e470bf2000466b8dbf00ae0154224820b0d9a23cc429868323620764964825d1a7601bc92680eb1a1d23ce72385f90ea6187c31185db0e5a110e70384f7262509966df800104ca37dc1058df90bba000466b84430c1600bc02b86cd09ea187a366c6890d461a5c6ff42659bf236fc0d780550002335c02b81d51c1618241c8838b066a1004227820b04ca183c70086cd259a2366344868b0d4637fa366c0570d1b214c34181d91c4209747c142658c12000466b802f0eae1d540d785d50be207246ff88d910aa44d443341d588021d5c2b08755072e155c2a992830a3a184c8dc843d0e561c842eb830b0e5a076c6fc405580021d541c583910666099402a8cd71b7e37e46c4860103aa)) (q (ReplayFast.packedGroup 6 0x15400080bf19c603a466d85dd01c617fc0f88cd503e6335c1fc875507060e2c3a985b90be217d40e581c919ce33bc93b869b0e7e215489a8a69198e001421685010006332c3038cf30e560fd40ee83e7039e075c3558c1a800744d45348cc710d206ac07b8cf3023e1adc26b86d908164a8431b8003103d00162ff8063000a099466540e981c6015400080bf19c617fc0f88cd503e6335c3ab875507fe17dc72386a5239207840f2861519d633cc39c862310a646c493886071986332c24b84910851038e0008817017f02fc02a81f103a902fe02a81f10eae1d542ff8449017e0ffc2fb8e472392185407180e920d6076c39c868d1c91076e31186a50d1e37aa074c0e300aa02fc72381e503c21d5c3aa85f707fe472422485ff00b2214c8d891d111ba140424b8499029a35342a88d9881c7015405f8e470c2a1d5c3aa85f707fe472422485ff00b207cc0f88dd91c02382c34884430c46214c8d8849723a102fe22485ff00aa07cc0f880bf03b637646fa8e0704be071c0e09219005e215489a8d1d08ce03a40718d0f0e5234ea0edc0bf089217fc02c80550e9a076c01782631976053c0a68d9d04c21cb439c8e490a320272131c05504be0bf401784490bfe01643a6814f029a32e46ab8ddf1aee1ce4130d1fb1a5221544299135236209cc68e88dd0ae21314271845f0b32408a12fc5f50eaa1d4c64487070e5a135c8fd912d04e5076e05f8e1d029e05346b48d8b09f6458a0d5c7550c2a0cc439540bf889217fc02c805503e607c405f8df520d6214c8d888dd23a214046fa8757029e05346b48d8b108601d407b91ed0286389494681e51a7e1a1c24f8e1a817f112402c802f09ea4a4204ec75501131854390405580020224668805503fa03bc6dd408983b6000405f91c3011200040ed809d10a61a0c02a81fd19aa02fc66f8065228633ac6fe825d03ae1834679920f1996180494b8cc303560c2c8d88491239d075e3ab8686817f0224000805503fa33540ed809d10a61a0c94b8cc3017e18040d5830b0e8e33cc9078ccb0a2e485205fc1db0002022402a860103fa335404e88530d064a5c66181ab061602fc679920f0fa2332a0d5c1d7247a09741318cdf0cfe33aa05fc0bf06160cac9008cca817f1d54448911b19be3e2c675409d8002015404481db013a1cb405f873b19dd02fe3aa875304bd0276044800100aa07f466a81db0c021a9430e85db017e33ba044c1db01121a0c42981ab00aa07f413080ef0892377404e830c84c3076c0d5844901121a0c429805503fa0984077830da52237ba139c5dd089e49220d5c0890d06214c0ed860100aa07f405f81ab1c8e09cc2ed80ef1bdd09ce228861f0d4a2c820d5c055017e022434188530faa44d40ed81fd27a61144300861f03561a946ee41ab8c02187c01784b91a3903ce127866e8113076c2288088817f1d543a982f30e92322204ec02f04e5022602a81fd03b60224077860100ae4a7c18589cf0356377401785dd04e637bc04e86210f221cb46f988912522378204ec5dd005e0fdc42a91351a3a4924534846709ae358402482f1023e03cc3c480bf013a34dc9088d0684e717743aa875305e617d43838c8909ae1cb4950912d293102260ed805503fa1d5c2b08755072e155c2a98753035e0ffc2fb8e4701de0224139860f237237ac6f987911bde0bcc644872d231509ce0448de1252237bc130c5f70eaa1d4c17984f70e0d0226723860100ae4a7c1858853236209846f5860f0c1a37846f992d1241e361404484991a6d09867108d3710a646c42fb83ff0c02015c94f830b139e09743ab8561072e155c2a981af10923614907812d1be623748dc8de084bf0bcc64441db80aa000467181fd03ab03bc6f24147888e388a044d1b1239e140490a405580020e2c1c8805503aa02240ed820b1b9209840a3833504be388c2a180f724a5097e0ea80891b92076c02a8001041609840a38e3b06260e441c58335084a0c34a50825f029e140489881411ade062c0248d4701ba09cc68d430d8112076c02a81d50002082c6e48261028e1094723861908ea0c3415080d888eb0abc186c74b15ce150a0a3c4751c26051c21e830c828f11d47098e470c1a38d42ab84c9035e154c3ab8561072e0ffc8dc8e230e3237ec0a38543829e35ba0a3c6031a8e01bc07b814688eb1d0c00084070a8613243ab85610aa61d4c23a8e33048a1a8c33782a90912039483a8d468a8710f494194a088eb38dc26483830722150c23a82cd060603dc2d88d1b0b6e3c9c2f145b78e5a2074435923509ae17822d8c0dd1a8e146471244758c6a38dc20385610aa615740e88049008a35bc27f8d1b091e0b5c26e847516f9150e12182a11a3603746a38519108d132602b80010eaa16e42f885f5039617dc0e48e331c6e384c2a18e232942182c2648d0b253d150e7098e370e5a015c3aa92830a3a10f4395830b09924a7c2d8878f1ade03dc298811e89931f5489a8a690bc635bc132c4d723d509860ed808903aa01543ab8755035e09947238e1307ee098420085d50bae17c42fa81c51c6638dc264851d0e4113266e481ab07161d4c1c883351c761824189924b0e661adc3ed8be515a618e42db4261811209947238dc90002388ca5082610eaa1c8439185010616097a132c1db0112372402a85c704c2184c30685190e4a) (q (ReplayFast.packedGroup 6 0xacc99d461586aa41da2e6c2b306ce0832011c02308070acc35842738bfe19da0f3c3950c29007e2d4801e817f1a8434990ec813b11142288ec4803f008c0cd8019003e169c06980b9221625cc05f80230802027471540b9803e00640698973004610046d940038006337c2268e0e804718dc4cf80b9033a18dc4cf80b90b06058401180190022079c3ac8403221609cc2df85330a52066448e8087027e24ac46080810256332a139c637133e02e40cc8637133e02e42c181610806442c0f387590802008c00c83ff11a209cc2998529129e04fc4c8812b1b1610fc6c744038c6e169c4cf41e7817218dc4cf84030c6e267c0f385290a66169c4c6894b0c6e267c05c858302c21004011801900220ffc8858199119604fc043812b0c41079e31b899f0172079c201c5a70815079e1398938817318dc4cf939b08060ffc05c857f03ce122432e8aa08b7f09cc49f40b992c21b3405c86970c6e267c9cd85cd0b7e00441ff801f0b52169c05986bb0cde235488580a107fe347c2378d128d9b02e434b8637133e4e6c008801f0b52169c05986cd0d770ac435d46cd915e17342df83ff0cde224c46a86430146347c88546978d2e247c25289208d77006406f910b0d470e0c1ca800104a102e631b899f0b4e16a49cd80190022007c3a99157221602e41c080df0d4e44da34dc4711ead1a5e35187710d2e1a6a351c9610c6e267c25286a30a6625aa351c4b3094a251234dc95b094a25ba34bc637133e098c0cf4289898a042414488008ba3008c008801f0786163c9ab9351116a047c2e8469185660d9c56e468f9df211c47e7468d8b1e1bbc08f817e8d1747cca38442b876210aa33fc93f0efa26c233bc5dd00724162322c0c105223dca31cc9b70eee24fa31bc4ad12e5189e156907c8c43000c6c746158002094a309c1092731181e1d587fa8c0700041ca83830546094a2fbc3b707e9099615182648bc70d7c97c45e18742525a2d9c3b10b650c3625f830c8bb34e9c08493ae8b8f0f847c845b78b0a13fa2d9c36307e916c61488efe8b5f04b4a4b45ab820e05522abc7bd2665154e1f583988aa34d041fa45438cb24aca28ec57527c113d61e0865b0ec913261e090e2893f477487984e2892351c4095888288eb196c96f42db8f720b6a22fcf011dfe3bec16a82270ebd110e1e1817e88570d5480f440587621012214c58b1109104615c83450e1a4582205c75302c2163c8854405857e0d541814397857e0d541e9833286470d9496c430d895a259a139c9b10ee226da131c5810ea6100c202816304c509961ea91c084c716842b2426193521dfc49f425f85664d920f3c57f261d076e1dc81c126be443a0ebc2bf077249f20eac3b12939073e3da883309c1072e26e841083930c8c8e341ab8b72170c33540f58bbe187a079c0410d0903a62c0935281c71cec34b928a817f126424b8d4c813b126c6a140638c221a1a02ac05f09324b42002c867225a17fc34c92cc8007111c21f8cda80030154002843d229e0014001800119be11447114005835e015403185f5017e000c0f88de101de0012031c00500aa07cc0f881af00c602740718617017e391c2eb80f303aa1a6430f8855226a03a46fa814d1b1503ce03c917881c7027431a8063000a000c02a81f303e237dc7118de124ee215489a814d1b1e053c6b680e31c1e03a6017886681c715842a984f9236e48d4246409d800a000c02a81f3072a15840d7809d07fe01342fb8e47017e07940f38df7029a363c0a78d6d09f202ec07b9149246a45ec9bc9446813b0274031800500aa07cc0f880e30be2072c0e48dff1c2e37a471f927710aa44d41398a69029a135c6b891eb1b2d038e04e8063000a000c02a81f303e21d5c3a981af017e37dc6f08e2d1c1e1a94835802f1dd6215468b91352356119c0798e26817f1d5c3aa840128c9027600180550eae1d540d78e231c66100430b80be80c70014001805503e607c400087570eaa06bc2fc8e47013a018c7118e33080202fe2f885d480c701540f881f3000600142fc8e47000206bc04e87570eaa0e0c1c585fd017e018c2f885d5080237dc22d80f480c737fc029814d00c6365a05fc00300aa07c43ab8561072e155c2a981af1bc237cc6f484010be246e204ec09d0d3e1a646f2409d8ac2154c31a84870bf21d5c3aa80bf08de02748ba85d50802116c4a040bf9bea384c70785fd1c3e05346c5851d035502762b085530c6a121c2fc85ab0b5e00bc23791b5103644d443088550c8a02fc2fe86230e5a038c7168e490a2a0272071c6d1170902fe6fc8e2300f205349188d92800b000c02a81f303e200043ab85610eaa154c0d78ce319ae335466f84010c2e391c2ea8cdb0bae17c42fa81c50392339c677869b0e7e188c42a885f226a21a4243846f081600140e78644800b0e0c1c587530b66001436d8c5f26ca0d345fc40058daa18e455f400381c6015400080bf19c617fc0f88cd501d2336c2ee842b035e1d543ab80030002015405f8ce301c6001466581db04be1754011801f00ea45740a18cc303ba49c40eb8cea84bf07840f2861119d649c42a88cc283b717fc3ab87550a0210b402f8cc303b617540f287d083b7007c8ae40638a3206aa002c00301c6015400080bf03e233540f98cd70eae1d541c1838b035e181c67986150baa0fd41f3893e8007) (ReplayFast.packedGroup 6 0x2c41128635115624240d788b1013e33741318cfe91571d4c48388ab013e041c67d490d86ce037c1c183f49203037c1c1939681bf4e8c0d98017036a0fbc1cc816126e2037a47dc8fb1356241c369897c91f723ec47f86cf120923f6225905891f71b4436a897a918b003c00b801d02c202c406f48bf836606d41d9945928aa0e6245dc66507825162451c3d7076e445a44fc3b3001e06cc0d7801d05623844a2c489b820e227a44cc9471365135e33394588873003c010819d02310e261ec903a845b10e42e0800f036600842e981b509ae067408c852f0e0e22641f983f107da0e241cc822d1211226626b889786ce4e8a44ad14b26ed1b5e36582de89af135c297898089af10e42e0800f0042174c26b8707023e226c45f819f113222541ed889712120d3436a86d6912f06c40da8907128222ac1d394970246251244ac439113622fc0cf88990b82174c26b87070a52225448389411156245c4c483a70b5d225601080170286003c26b811f0ae6225436a8fd51176225c09688a291774ea449087b5122220cc97d4895912a23e448088bb025a237244cc4d711f6226449a89230aea1b543da883325f6249c462890d11760ae48ff48c5836206d41ed813b0e3a0cf245fc89b001e008426b811f0b82174c21c8707002e066448488fd126a22fc36a88c512923f54294813e929306c4091812b124e0d7c93748c5917e005c010813d118a243247ec9b3119a0d3436a88fd1fed251e3ba89a491fb005c010835f027a2464462c1291fa9226e08689088daf0d7c7fb46978212043444a44398a66003c00b8087118a172429484390a5e17042108021023e1a5c47e8947021225bc44a46978a66003c00b80870b9214a421c852f0b8210840d881af021a251c34b8e831d0239ec73e80390bd618e474246978a6614a429785c1001e108400b85c90872021c0868947129213142d385d3004213542c0807f0d2e25bc44d8967093e1b5c0d881af01d63c0c77d8efd0c723c1a4b7c533001e005c04381b1035e373c3a482088d2f1d4c0078d6b0aca03ac07780e51e0a3fac7b58967256611f434b494791be111c2268ffa91bf3a0c21f8e80918b14bc0108529001e047c299801711fe251c4b788c5010e02040cc889f12ce041c46f8e4c92df25d400b85c9087200840c0812b027e251c2e0800f0842005c04380811d1e10fc748496b801e00748ab934b0169237e04f80a111be334c4a84967801e00740588cd32105248e44c91dd1245243e701890e928b0d7c19948bb86860d1c47d43898362003c00b802102c605844b08119071204f44a28967117622540948d871afa3554189814f0212367c66488ff24aa14c46c68d91088a23f24b3c021002e058c1c4813d036206bc4b38dbd1b56361c6b1831905b238243a18e0492cf06c40d7896705a635e41888da492cf356c1888d54928b008400b8163071204f4007816112c2046445e889711f2041c6aa812b291224421c4c38902c606c400b8021036a25124b0c00f004206d40d7830105fe1bdc08d495b82c21d4c1e19116929f17240d885d30e420ce24a5c5970b3a31da4a2c33328520cd24a0c907069a24d249fc37b066524e6454809f11c524ae49589350ede24ca495c7770efa26aa490c3412849247e0ee917c923b30aca36946891e7028c05089d491d7004c00480b291bb21f49bb47998cca1e6246dc74f0ae61fba46cc08102b1235636984e291a3006c00a800291974dd400691ac9187035c77648c18b2e4cca457c09f22024c1a126d2fb049a34aa449c3bd0ecd127e2ba810f093d224609593b2849b20cc3e0423f847e09341cc4883862a0c44846486fa0660c4c813464f878233f4a1691370c9e1752435c0730869219e314860f0ba91e7e078879f02e10be61c887530706000417f87068497011412582f908d1218602389bf084617cc3b5485f8c56024423240038006511a42dc0032909214600193429097000c9514849800650f21b6c00306d9210e00192fc904b000c608481f8006505240ec0032661206e00192d2902f000c88147fb80063e023dcc0031a791e460018d508f1f000c46147898006236a3b2c00325351d3600190528e73000c8954729800637ea391c003262d1c6600193228ddf000c98646dd80064c9236cc00326151b3600191d68d77000c8e44121800604822eac0030ba9009600180248aa30ec42a8469784921ca233fc35922f919de2fe85db254918e63058065203237c407a45e389f2493a2e8c18b270116fe020841c85af0b5c2df8abf0c762b122dfc6430c7a2dfa16bcb83158e18fc5cf422d800208b46d68db705ae3562116d1bf05aa0b646b24225800208946d48d07045a37a2249c26700ba124a205c7550ea617cc4e64401a81220320a3d1c3028e338a131c2d919f509862ff80f484531844113c27d0d0d08960008225045236d2112c227044a347a114c22919fd05ce2dc872082db04240b640b9875e02940b94023871a0dfc17f401f9d76111475e40198006230c06f4011801a480a001c003133e007c31c867f04c210040d340038006098c00f85a70816067a001c019002202e40118533010e000c4a740b98b52169c8858163017110061e1934b0ba10ffe38e85e2800710041ff8002861b13ec6e740238b7e007e011801f061a267a30ac3d30c2918de1aa917c8c43)))) (q (q (ReplayFast.packedGroup 6 0x1db415989a4802f034419287d7002e266a3ebc7d71275005e0d8800f002e06bc116836510de082247ac96104591e6e15c879a864b0c9449d48f1838a4ec2477c58b0ed5239e35886290d65239606780cd004a2094a0e48e385522386105803f0409234621f8e18919b0bcc5404449858a4b9a03cc079256d0986224826091931c5c1638336918b0a9488a48bf87865172375c00d0012050a2c2c58521ed0be63aa82f8847f000411f451d879e1baa0b6c57502d902e62bc80b8865b043c28e41cb806e072a15dc38506590a4e14982ba91770ecc9cf48b1801a234231bc3d30c6d01562228054872b0e1c1ca485f88fa217a0f3c38303cd228e0008db0913300046bd481d815620723dcd0710f7120563a9934e863f0f6418f47fb876e491a0bed13102f90e3e1c794488d2f0e7440a466b86964bc2318c3ad0c610b8e00082e28c8b0f4c98f4395872a1fea316c2c70d911006109940686831d4c9fa4317913224ea112c8bf01bd068e1a082b9284103460688753062e0f04112911703460ab445f4225862e0f0406881af044a0fac1f69011117623246534225862e0f0406881b3035e089432d82592566259a18bc00f003a0c5c058895b080202d40bd80d1269608961128ca688030fb406f431788020c5c068862d0912329a316c401062e034411284898c5a4d2a200c0d1114623941f6895b03410c5e3a985cf0b8205dc18b8401076e228c1f691170aaa4b7c33582ab27ce32f2200c401091118b61e181a6891303440d24401862e06c40d7840112b60f0c22183db0412373c17a864506d1100606881a6844b089449d431782ee03440d8800f0042080c244895d096e045447089030232028c4ad83c507da24b40d2834d07b606341ee8f171e5e34346848d45122623c418b8400891305dc06884430912255409388c8891312dc25c8993024f0acc0d340d18ea61604477812702c20f0c316915712d64d2c0bf8dcf0912034434b82031202005c2cf920d129d1a5e0d8800f004206bc91482088913049c1e1862d2696455c0cc896b0912256c0108017027a0f841ef8919119a239c4ae81290532028c1548f148c5b238c24445c985ea0da2244c127033a24ea093c127127606cc3a983b7036a259c47283ed0732158c074819b0b92160447c82a709124f9c9098cbc8b93259c2e482b311c91726093893a86930ef4316412787c223bc34b83bd024e0cfc1a485c9033d0d261a4891506822412093c8e322ae049c34b83bd0736238c8ab88ef01a20aa446283e9101a1e8c45888e71212027c91648c5879223d22e4c37b11de17240d885d3036a0cd4199813b0e411a5e471915711de03443a9858111de0f8447191571abe445c1e2934b0d120a3494085a107b6231448089b906d220d4458869711cd24062e7800f002e00842e9801d010e149c29688ff89aa3e1a471c8ef11c523e62e785c11bae0ab433548efa55208b2472c1b3035e0edc12880de9147058c3a988a291c726943bd89ac919312dc25f895882df0e842bc816e918f06d40d783b905fd23161a98347122922f61ed8bda91730d941164349869e0d2447c48aba7d21f8a454c7470e860c1244dc4c5093d220e1ab891e90df14cc04347d793661dc44d64713851e0fa2375c12f27691a5e1d08dc107d220343d193a912f24d2c4a843278b164e1a0bbc0df12764e8c06880df06ca08b40d3800f003a05dc19383c30b1e05fc05a934b194e08963bf89a482ef4e8c06880df06ca08b40d38177109a08943228326844b4e8c0688365045a0894193c99b064b1ddc4d94225a746034406f8365045a4eaa068d3a301be03441938225064a0bd44d68697033e1bac3b88dcf11c91bae34b833f020a1bac95a880f0f56233409481548dd722f41e58d4510161ef448746978d2e239c48c839f0332041419f92b5101a1e8c45886b9813e05aa34bc9ad0efa0452192c9ad118a0c943a98327077a445c0da81af060e1bf4112800f003a1a5c2c7817f016a0ef43bd934b13491a5e06f819f07ba1bac007801d016222c44c088e7013e2652192c9b327460cfc06882250d2e238c48a92b5101620343de87a30fc622a43bb899703320c9234bc77104491a3634689ab0ef6268a346c7710eea2682304c1b1001e005c0d78087040d0e261dd948e864f03449d180df06d10c964638b0512d10346068822581be24ea0a2c697113623fa068d3a306ae21bc0688127001e008400e88e70efa266c4848199016222c408c809f0d19049e14c88e681a303441c486ea81a3037c0cf833f01a2256c0a2812707960fa440587bd1c061dc44b6412792b61dc446440d1867e005c00e83c5064a0c9c1ec88e71a8a0344405880d0f7a049c7d288cd018223d2093c3d9078a049c45c8e0311dd049e00b801d07b203441e2830b03622424466815d28e203041128d351f2a049ca048609253e1ae43eb882d0e2521be9d18357067e037c471829910de220c46383cb1a8a202c46383cb0f7a380c4b4488387b606644ad892b132d21be482800f00420074058893911520464346c1071dfd110e2c784428c8b003c010868c887310e4322886f205d191618c8883211110e685288832065037e06f83eb2745089647a8017003a034432240df844a243406f826384c6266a06fc0df0ea626ca131c76f13590896473890101be003c00e8439033a) (ReplayFast.packedGroup 6 0x1f5a1bac9b5030a0dd21fdc3b706d90fde0c287d7127a1df44d7418590b60d9c42d83f70fae11dc4c189b50ee6269c0c283d707f623a41d982b107e906163a781850fae15bc4678597081a1f14082810712161bdc20243fb87ee26d43eb874f030a15bc0ad83fd07f61f8c3d884b1100111de1fb8185109e26d21fbc85b030a1f5c2b783b7284622b43da883313060fdc23b895f0b1622143b3890b0d96139a23bc4b50fad0fde42d9423115a260c3da88330eb211dc39681850fae15bc2da83f707fa16b43c1888d10d215a436d84de8ad315a44c148ad90b6508c4c181850fae47744858cf1110a162c4af8e1511d2196c25a89a690b724f423bc7d70efe1ddc23b45698fae06148ee810f0f6a20cc2b4447790b606143eb856f07ee0fec4da89a70b0e371c41a948d099218d4485895f11d24c6405284770f6d216e4c1885b0309229e10c8324881b06140ad83fd07f61032430c2b9068a4e32273c18507ee0ff408784e68e9b43cc9e8454f8b4605dc0ca436f87861d341b7854f0885205605480ad00491f161fe83fb119e246c0ae92e9234515a61fb83fd0ad213823a6c04b228e497445f459d8aca165642f92b28b270acc215456b83ca02ca2a7c9bf117d06162ce899d030a26bc3bc877d030a0dd44da893d134e1286a4584b712bd0dd63eb876f135d06160c288b306ea26d42ce899d09421ddc49e44b18b2a25c2250c3b50ad616744ce856d0e9e0ff41fd815d0b2e153c3e387731182468c4d388f712360d748ca43f989a204cc08892ee86eb0dd42ce92b3133a257c32c84bf134d0dd62ce899d096212844b2852b1299061645987c50fae06141ba812b0ad506163eb87c5030a22cc1fc856b832e233a1fcc7c50fae22cc1bac93d0eee1df44da83c3130622d44d7418587f20ff42c98505107e1f1c0ae818706ea1d342b5856d030a20540618962902b20544af89b52916508c412c9a70ef226ba27ec3c30b1e2184221804b09fa108c2f788be900b114c22c8ece8f8b1f14459859d104a26d44ce88cf0eee2012412c7d7119e12dc4af8543134e1dfc402c19712791f5e2ce899c8f8b16741fe83fb02ba20942cd812b0f8a1f5c41f87930f8e061c1ba88050ad215c4453892f1332255c1da934b194d16762ce894d095625c2452c4610165228610483f3040d10369bb857b08191d361fe83f90e99227e18484350b72002420f4897883a106c004902090cf408c27048258b361f148cc94708d2f04b434b459d8a5a20942ce449f8da6127a412c8251306216e1fb83fd102715d408481cf275116762ce88cf033222ca3cbc8130f2e20ae95683e88e9b1d3441d850488ef20ac23b484f8af60fdc1fe81091087073c6ca482fa1e64e9a412c93d0b3a066c467481f907220ba40ed48b10374d2c1e1819e8faf166c0ae83fd07f6236c3eb4815830e0f2c49e47d790761f12097c70d079e04bc697459d8a5a149c299859d10621f5c2cd87c5107e1f1ca38881510360fdc49e80e90d964f440ce88b2903714b44c148158a66149c296859d10621f5c2cd87c5107e1f1ca388815103625fc492857b033a228240dc15d07fa0fec46d8575126e067445648158b361f1441f87c702ba1d341ba8d2a8faf0fdc1fe8977130e1f5c4c586cf0ae6137a3ebc7d70ae215d44a988a507860674494934b0ef626122cec527102a16742cd8964902b20ec3e2898e8faf0fdc1fe84df09c21b2c0848dcf11491f161fe83f902561412274c3b123991396272854109d11e463e287910f9b1ddc3be8cb48f231f143c88c228f7308b40ca47918ede30823b2c21306fa0b1412988c5008a00923a6c3fb07fa1fba39cc64d01651ca61a1834716dd1c8e2c0876a8e33518c9ca46ef97362e6464386d519511b7602193c102351b661508d248ccf04545bc464f98761dcc621462b8c56041c0868a0c8c5727840848b768c130b643e681bc8bab17b431580b2801f003c47245d3801e219a2e7c00f0c9d1706007885a89ff003c882436d801e0db226bc00f10850fc60078814864b003c4124317801e207a131c00f103908b6007881a844b003c3dc41b5801e1e420d9c00f0ec906c6007874c835f003c39c41a9801e1ca20bbc00f0e45051600787188243003c3774119801e1b7206fc00f0db1034600781208167003c2ea4025801e0092010c061247d00764278766802f4c0c08f400f81a2005c007801d112e0c9200ec263001f034400b8177001e00740ce889e803b007411687d6803b003c00b8177036206cc0d7933721f2197400e83610fad00760d9801702ee443c00e9251118d003e00b817701be00841f8800f06c20c5a010c0170b9e17041df80af09ad003e2e085d3036a1c0400b80df0c1210f41f88177043e003c010801d01660464233857f062e0ecc1f59459044a120c2ae84ff0289037e00b81770366037c88781a887e3005c9d141b5802e05dc2e785c1036600840da81af045a22e471490f9118e443c37b92750ccd098e068826313650c5e0688316835308b41f841458b82174c380800f004204640d7814511f63f840d48ffe81bf005c0d981af24d2037a437c3bd0e091a36052932d1c290fc63468931126a1db44994325864a266a00bc0d1002e0fc40ce82b3194e23d44d943f181a226cc43783f1194e23d63b989a490df0acc00b43f1802e0fcc1f888f5135a)) (q (ReplayFast.packedGroup 6 0x1621f800487e30f0c1f849a187920f2c52c499f87922cea4cec7771901037e1de80df0ecd266e0848b6a8a9b1d3c36a8343057204342a64999961a18ec5884997807a4afa4cac1d100920114221403d807600f20b8d45b02e1264e1028f2b04150066109801890e701444399486924b24943a549918082108a4c7d1eb0a3d26368b88daf04a5262e80390010e7e3fca4b8c7790ede32ca25bc927096e0ab42da89709313021420b845a930f1dcc65a495d92ba2cfc0618a54930b2ac43bc8ab2885f182c21741e783ce0ecc67483f489cf183c4b441e987a623da00cc1e909ce00641cc498380a206fc439c63510e5139e16381eb09cd26063698a9c92ff025497f497d8b7a448a4bdc7d30415008e0e08023221d25e60cb80d6899b453c105444988ae133209ac135089125de103949b229925d61d9836712e70ab456e495f92e603044af49739536031452c464f8b4a193c61f4971895a12fc63d496792ce32424b7c07100ce082a4b1c55f12c525b60c581a092d705948b2481980ce20624b4c6b111ce1a1a4b3c773192d13cea1784f3023d259612b85f104a1258e2ae93df0731258601280ab0131257e0618b4292bb03140608a9692b72c6c5a3810f13b125661d483a7140912de25b8957895a30124aad127280124ae15c810727f512de49584b726a23e4225bc4b71256254e32e9158896f1ddc25b8c62925724ac669894c929f253c3be877f0eee32ba4a6c94d12a31dfc3bb8cb2929f253c3bc8773183d253e60c876f1835253660e87731845252660e8779184125164a4894514f5252606180c514a1251e1e48b42928b0304595494196d604244ef493d808243f249dd05d24ba096249ac62f27c924c649a872912622eaa49ac729126924e60e082af21f124de5a080c314ad24d61a9834d16c124ce1a38be492630d445ac492f925e2dbc60f86d5181124be8fe8b710d9e2daa496c3bf02c20e6499e82130d0d1ca61a58728891f1184247492b897e12b425b8c4685cf00041734929897612b46174927895a12dc62447b987ba1ee2492c5b90e0d248610982a1124100f601e8442814f047c01280a70885133e26786c89247006c2688f8692430efc9b440ab814e02aa330c6610e090d061628340921f084c15282508c0706cc301490995621dcc55a48cd95661dbc55a41c9839223dc0d88282903705142e6c67b0d610fee47487651036373c2c792df12120edc2e69195119a0aaca45847528c2191c0ce81610ea64cec1f5808f016a00ec1db9367055614dc1fd81e1040d17363b288e91036522c2c784751212518496f8dcf033a058412085cd121d246e7b28f73029239a2487c3b70ea60acc99d890f07d70fac1b09226921f0acc3238537106a0fec94e86110d6117363b2890911d2206c2c792df26ae2a0415985cc921323a422187651036373c0ce83b71212465417a8105121e326c4748765076e0aac99d9475154e2e5ca4a8bd8922f0054004811e921323a43b2881b088624240ce8dcf0b1e11d4573918d0b9b0edc99d8367280a1732484c7650566206a47ac8c101822d2a45ccaff0ef22c02446c77918dd206e3b2819d1035222e00d80f9231d206e445890919311d9647488b9111a206c47488b9111a19643b2828d0d651d9647487651172223448d91570a864d2c1de839b181e23d42968916923f1aa41548686923716042d091570cb2150c3b1934b06f648e43a9934d291a14cc37087490d5206c448d9467049649949268209032a1aec230886292371234245846120ba484c48cc6bb0411245e5818a33193e2e5c1a78c848c7300e42f58638922b028c08692aa922719340d44911869a041c9ad434f869e35049c687a306e236e207ec0fd0501243e0cc8764921b46a49f7490b858a0cf2117c7df073a0f24108822f281102ae0558024921312bc63546c38d8603fc26a49078da60434a1049058b7a4b2a481c8eb23b10eb62b286c709a90de61d6821106f124063b98ca691f7041c1d386b891f307042a848e991d2328247bc755230123a62c887650ee231c464f8533095630e2467c4bd095e30a2206c40d084106160c2901c800f06140034869842a0c92400c775193916463b28801181e28cc1d7888d1172066c2c882ab11ea233c2998aa716061f8c3d887b50f7a1fd464f8869085631c45cb88e91c06041c1a892ac91eb30e42558c7091d31b445cb48e583ba359c69291870415236e95c813e89431acc31a81b50941233e15585b48b2322343b288b9033628cc1d7815b0e9e231c5538b0316921f8c1e880c104220a443d887ff0f7a0adc2c883d306b6060a463c2b10b69231615388bf86b64cec1be8d66917332742578c70916704a45ec488d911a3152456c3b305624cea446c4a518e121a65ec8b0518e10dd61d983748b232f645a483cf0b21216e08381091719213e1088291046920961ee81948c630a44108863090031d940ce8c0e8faf197405792f688030a9420047c5845a19a23ccc0af26a91e0e14a83c90422419c6a247658eca326a313c3610c4d1d962568c708db70ac42d945b58cba1aca2d6c12917a915a630a946f0c6d139e0d98764896b163c23a44b18c861a32250d2790ebd11de1599426881b003426a43fd86e64cac8b540fd81fa01d40a143f784260a843cc437585624e3a0c2c7d706ea0fdc2508185104a) (q (ReplayFast.packedGroup 6 0x193406f876719a620d43a983d3057e16940928d0503ca13a44d9839704820874431844300264832149c00718220c8c60c829307a234ac3e187e90a02050415e8725135a25c41e885a501820d847c482b322aa0844148826903a610e215ec0070a0216945924293924e2334a458984846f0afc1b181cd07a60ec40b0925b267a06a42b441ad86c60ec42f240c985621b6c1c394070341001e00380c9183223f44744007896e001c2338926800f0c8c6088c19019206b44748007120a1de2003c835076210a42c5876926a618d436583fb046e22e42b785970526320c63684a7000d0a4e149888c846f28c44e88293143506b61d88aa307f623a44e08297096e291c30386f7278e2a22092c3b112a210a43b48211052222bc4c340c9988e30f2063c6550d6500ce4d38c7e800f0eac10883d102ba04246a087b10f6e1ed43de87e1106606240c391a309ca138c06380c9024a152c26387ff0f1a0af40d68821000e38340198236988f30646088c47124e522c25d84ad134e31fc2958c2e988f311c3b9c4ad0ee5311e493895101820a441e8859726661f0c3f491f9095a1a4c63d4675953619d45584c3d864612b454d497b92f61ac2615c089272917962f2838504bd30a63de92ea9833333c191c323182312b45a14bf98b8a466a5edc6c705952d86050809f157d279636789e493571c7498d48fda916249a442c20511c250ea191c323095a2e2a3bfcb61274d1a464a6858b0efd0c8e34883230762249c47e858b269622140cb898691fb0f5c2d28197148226ac47e85b3056628ea4abc4ad14450c8e1918956978b1c345e349b38ac24cd24acc70d17d11a46256869092a30ef46698429269626ca348c3230d22249a3b7c2910ded1a4634883bd0b16334c3b4934b110a18d44d989590ded1a460b485a50ee6301464083b10ede1a4463f48af8c6a22ba3bfc88512991df662a870d17791dde1de877e8b8f00ec8f843238eee0c8c1f085c70efa1f362a189268eff4d2c3be477786461f3238bc4ad17891bde10888ae8dc74cf40d444898e2e1b8a191c77f0911045e37b8117064512263bb848917422544482c8850b16249a244c905174a249c1f085a5091124164938429095a2672345c3cb0d150b6e15c83cd05b5229648284d48833122c8bf841911492f5e75e844b1d711b7e1be86de97074a3c1044b5f81ee472a4dac60d016509668d782588df304242ba937a8dcf18bc35d46af8b0e1d8c35786f90dce06c24cacb83086d24fe1be893e814b0eac0524541a4ae1ac2196c10702aa15045af410f821e1b4c8a8832c8a8315043d34545825226d2117c7a328f605ac2a2822e92934b548fc4903869a4434433487387b225223f8c3c30b1e1fc44ca47138482489a301c7132341127e7ec90f306590c7e262849e83d30d5c18041c9856221cc10983d5076607240f489031bda0c7c33d860297ab375c07486e10c8e194c954836705664a7435d86b0979b195c3594bb18d9e1d7a5d5c6e902412e365c68308973f4d440d34b9ba44a0da212cd1b704b12e364358b82970b460c053434184260f641a04b838c1e453c142479b87521e6a3bccc530ef231425bfc34316bf2d7c721487d90fa390a2a0c54121fd18262f4860894d704b40958a6a96f351845e8813e96ef2dbc4f1810d14252dbe083810916f92dae04f823496c32d843d84acd813e2b3243ec10706a221f2433c34d073a0fa2389d0fb0b5f0e7c1e487128b570d342d5446b868e16ba144c28902da11c4235886696c320e488442898f620a243da49f3821a27ca5afc10710f91dce63d877319012d2e26b817e94cf04b40958a6696930ed43104b41821a2f32144c83302b60a22378c6f119e20d643298647165706a43a54b25906a14da434c37f07e90ee636a940c85cf0ee40b183db06b20afc93d8ca306024cf40e682e7035221a2590c10917292c7e1ab9394944b0d5c93d49e786aa3f6a42dc85b13ce0434512436d87863494528821b06d9238e1c6837f060521a64348d2c914f0d7c15481dd11c6003c69288a725812c6e490800f0db12c068f59389023d085612b8255071a08540e18325066d2b1e19f9402958b1a9c9594aa18e1a29e254ec12d152f04ac53c45258a4a28ba1ffc13b07fd29ee0e3820c939b24d44e6846494eb0df442249f7868e27da534c049040d295e2f785f3292129561d88361177d2946154867b198126be2d289ae949b46249c74a0d9496190c55749f583ba08224e4c0a3139127861a38a74939f0d3453049cd84360a0a4a4c1dd25b6349200cc00100311df64a4877d0efe32c24b2cdcb040d0726109890f290e259400081c893730edc31049b796aa1dbc5ab49b58696525a4d9cb0d0ef22c3a4d8c643196526be58888fd1619261e51d8779147d029670a80a5220125c64b88987196126b65f4876f17cd26ae51f876f148126a60e9863691a7028c46949a78ede320209ec075027918ce31984648c7718ec31f8a4c934b00f404349a386a216aa4b0c291149d25661488297161918ce319839892571b344b0490786a6241a17bc3a712550b9e17b82e6929f0ee494244e987a613a2403c94f100d24061ce895891fb1a24480445588aa4bd236cc2130db1220e1ec88828397179c0e5445f874a117a302c5dd11f90616302818484c7093c131422585520892457c3ab115d) (ReplayFast.packedGroup 6 0x624b3c2a10db2077404691df1c7a070c103496184264fb488a432d86a20cb2144c1090aea13142cd815d0511255e448824d0e6650aa4a8c57901421e7a4a6c7550eae02ca3d9c3a10f664ea22e7c5810b9d24e60018cab17c20d145ce4937a1424274220909e92530abc49c933f221d249e0018cac924b000c556492380062c2a489c91314be1b3c53149138da22602484ceb101d63cd2482c0e51f390dde001837691fb000ca0f48f599ea16ba46cc00318751b3607380ef1cd509461df86cd01560942469c687277523362c784c980061322446c88d1749230665a88b998421dd465848b18ee21db460e48af98461dec65947cd8b1e05846e792b32612217c3e644c98992329a446c771174521460018b9c822b000c08a4803800604545b647e98ee232523e6d1a902411f163ba8ab08df7000c37d4797852a0f248f987ea8f1b000c653422b845651aa3b7cc7b097a30ba38ec00318ed1c5e38e9346854b020c10341eb9a320ce200cc21307b223dc0d882a504260f6447b87e903d600640d98252897f0d4446c44ad81f6047a019c937018a030454c4003800612b45c584bf00651abe1af813b135500ce01984ad18f516961a687968b170d7c595456f8a56021a136c107021a28ba019c0330f9a09b47c8452593962b5a25bc2a90d5d09b647e803384da149425b85a5055600cc9b383b50342229c494852b11d212b43598c690c6a344451087c50e2d15b61ae938f14ea29322a6d4110f4d14960198531125112de29287cd096e09b2292cf91096f12dc49344bb8dea28ca25bd48b096e0ed42c58525136e18841b381970a9a14ac25d8b368a9b296447481410256035c4af94391651149625b83b529160acc31081970a4a153456a83430ada0d9c280812d0282035c7ba80c5018229122a6c4b7076a522c15986210a4a15342b6c8e90a5624a22a6c291096e0ed4a4582b30c4214941b381970a02050406b895f1f3a3dcc1a18a968a4b065c8aa88cd135a0a440ae83d11182030415c87bf281234d451b81291b0512de3b789db1006522c2b788e90ede12dc1eb885106ce097c1be884513f60f3452089d50ada08442a685248edf200ca45856f11d212dc1eb885126321ed43d5876f06ce097c295837d166e211459481070f191dbe98c87b50f560f5c159836704be14ac1be8845020e1dbc56a8ae90f1b0d0c46c456f92ae1e3442893190f7622241d3856f29162d5c3e282b306ce1284594478d90a2231c3c6488ba8ce49923c6d48b09760acc3b7878d0a622ba23b7d2590edd1e3657e878d16212146a458033895a00ca355c2b30d5521260958f72904301a409f4807855a19123ffc6450341162e4a98926850f0a1c2c547e9854a44923eec3092136171449247c58ade1bda3c6c6d511351de61be94788eef1da44cd477398421c345d74769820e04344ff46f7825a2dfa37aca3f0e1a27ea36dcb33079a2eba065cb3301963012087c3a7021d096690e82588d2315d49d04675a2ae2f521dcc573077113ae1e584ea868305941a0464f98222c62326c10117b50fae1f783ea8a9b0ea42a6434f87420d3a325c165124518260b2888a803b1d5400e4607806a18222f2c1e30411165e33a8a588b27522c52b841a8b1727244f8454b8c7a318a275c3d1166513962c58743269a244c3b144d783ca0462263c3c913b50fe631a805108fd0e562c792b30c8e037a17dc99915e50bb646982ed14850a4e275847e84b70bec12d428781422b320f6cbd10885001e1d5910128f5000e00182cd000e169452a81a483ab00b40de4003924e000c41a8293059a001c0f681d504db12b41ca41ed852607b41668007054e1a420f6c293059a001c1ee85b30d21000e49382cd000e000c06780cd05260f740f683bb0472065c26b822d10a2062c081855d10920fe413686b10d2107b62d281a705260b3400381d503d9000e493800305260b340038287032e0aa4348442988fa1aa21cac99d18090a1e2d281a700060b34153800683db0a4c21487728007249c1498365052610a4166800707ba1694263812504721394143800303be07b410542878dea1b940d8828714a20e52272c3dd0b662532263c293059a001c1ee85b31f21129e23f86b2887306b40124225842624e43258224800722c43e2800287f30f740b180cd019e09dc425438d88ae18620e3c1c726d90a4e49382cd000e0a4c2d2935d14aa1e42191c5cd02321aca10dc21b050d0c060fa8300857b08e44244293859a001c52a85a5100e1ddc493407b83be020c03d426982c61f7207ec38d01f908de8a78992835b0864970412587ba0fe411c822d0cd2153a064c5bd0b721caa003cc19000e30441918125019210ac14685a5120a249c28081a1046e164c48483d11a5603044d782930f86084438587e9135209a2064cc19024a0c8c60880070b4a068428085a5124e0af406481ad0b1a10e41e88d2b0f821eac0a0812b06c60ec4159825f070a129c3a5853512d21ac4308820b040a01f404182fd02ae05fc04d88150206130c69784c7095a23d41488ace898f035c189895f1ee110e615e8501124e169453c80c902820d8c15984a70e9649fc37286b30d621e244b08438894f488435842bd920a1dca149c3d11122259c29884bb0c9d04960038c19076214046088293024a18844b8412591fa249c2c583b10ed2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22d46e7811f0d8251dc22142cb8fe20f0c3a9800b007a08341b481451b9e170c544401d82c60f7452893c50266069c08a81450fe20da400e854f007a083200ec3c30b1e1d4c10c8399003a0b2a168d1ad1239074e0e9892682b7056c04f821105a1074e08a878d03a60b7c27a84b513fd13d623a856709ea1b2c4288785a25e0bda16fc78d2916161a0e9c2df03a624940cb89fe85bf1e34a4582df0b0f2ab425289b685bf1e34a4582df142a129450d42df90a20eac3c6948b02d227c405b83b707c20ae41a1810702d61ed43fa82df0d961d9c2c3811d0f0a223c42b88e11e0e1cec259862283a721e4493818103422a4c08a81d310a12d0e06080c313592cf61b38b25034108be0ad839d013e08ba4b6c25d0a960f641ad896d06fa0fd24b6c96d16730d6c6b346e784324c4404c8281223e44843734a6d94da3edc21f8fba94db112c2228fb4949329242258445208129ae095812d14d91c8e3918a6b17712cbe55a876d156528f651e86d3145905ce2de817296571b443698c8e899f133c9ec813e964b0ed45df49f18146027c4f84283843e0a0a504c21f11e6027c50446298c5206ec343452591e6149404f89fc93bf1ddc3b489de92932e8408389488ffb1ff44048bf0964726045f94329840e08341948cd896372c6c222843f21b12c6e869844b21c12c6686f844b21a12c2e4798b768cc31d9c89b801d0cc12a3647b83c9081d2a2e1df93f695131b048c74a37821228da39cc4b316b5197e32f873883af0d5c0eb4a6f88ae4b924e5c4f916bd02764e5844b0139296e0958c0e9493411c21f904294873a042258e8488e342dc2388f46900f201c8b84a299f8a510a506c3a30d151c8e5358129151117ce2f9872291df417465288ee9397272c226843f1d9d272e7638447219923be92e841d0d0a23ba4dec47308de3d3a4d8c3512855207e40f910892230e8448849499742043451444cb8996134408f48eb86b60cda449c5811125235e1929389004921c63b98c0e90131dec62047fd8ef62fca3b5c76d1901005e954801689230d3408684908e030f44448463f961a18ee587876d1621158e52481971395157e1d588090469156641886908a97152c15384af168515562dc8c148a970a9c1598b5287270f4406089490fd50bee805904d02964302141c8f3013e2862129c2fb04a618fc2a54253936231720dfc63b148618f4546410f941a2a2a071c2a7037e0f541c982a702ce05946a4802500e20a0c033807300de014431a838102c215642af816328ce23ac1298663036e07040d08dd70ffa0d6c1b386b301c6147c890911a81c70cfc47480510c6a1acc2b181610aaa058c89087010ed6121c46b80e310e204ac0968943082629bc4de810f14b529ce095812d14e51ff61c0915281c7366c0718d908ed718d42aa83810ed633840718cec86370e4400082fe83a7252c1a18129079e0ae48d187c10f561ff418d81d302ae01f42c7878d09920acc3f88206948b0d0c15c86d5205125be4db834312dd200e522835306a2200a522ca45069a045451a4b098bde1aca352cf5b08e2436234ac69f0d2a1a94873487b8082108207ac87b01e9000e00193bc8ddf000c37746678006199a260c003098105e60018178960f000ca054af980064e1257ac0032835294e0018a5295db000c5a74ad7800632a2568c00318b12b3e0018c44959b000c62b478580061e123c0c0030f012b0e0018b22955b000c5dd4aab80062ed2554c00317b92a660018bde9527000c5f04a75800630c2538c0031895298e0018bc894bf000c5a24a598006322a52bc00314e129260018aa8948f000c5f74a458006304a51cc003158528de0018b8e946b000c5cc4a3180062b42513c003161128860018a489437000c57a4a1580062bb2508c00315f1282e0018b0693ff000c51c49f1800628524f4c00313d127460018a269397000c51a49c9800631d24e0c00318c926de0018bc09367000c5fe49af80062ce24d6c003167926ae0018b2e9353000c5a649a780062a4a4b7c003170d25860018c72925b000c55548f78006305a470c00318b51c5e0018caa881f000c5a8422d80063092066c3ab0d71006603b806908b5003e0ee93db0542006447b892d11c2258400783bf07660e0ca438213221e1b6449a8717019a08b419286df026a047407d8193081e069a4b3c80708b523860e18085040d1c5e00c93db054223dc4b083bf0766067a007c37d05421b640ee835f12de23840078716925b0a8400c88f727b6258449683bf0766521c109910f12ce1b624b8c5a70ac9259e1ec8967274a021a4b3c383126a0774105835f033e064c066822d064a1b7c09a8433023924b69ed8019054223dc0e1922f04a921de79880ed211504d63068877026a1c8238bc1dd23de0f6438b918491ef0a8400c948704264f6c36c81dd07b234cc33c86570362253416388f7125a0ecc4b88966933b261c503499b933628242558a10933712cc2528a0a92e324d44a6818b034e064c36f85a909fd259e1ec82a10032521c10993db0cae06c447b83b31a662534163892d033d201e29691b68caf195c9f8401985421b64046896702c20efc403897111e20062403c967100e2c6c1af82a10db226664b791d8900f259c40388c1918222be45888ae930f29044c2c771147d26066208771188525c631a865700a2) (ReplayFast.packedGroup 6 0x86e08e821b0c5602045eb41ed800a196435441eb8eb21a24093801d0a5e14cc002841b235e4eec2be41458dbe07aa093c1ed024e194c32381a90cb61bc400284770fe205141af81e50c320824299899688ef07b423b8675033d11de1af847684df09bc0ca447783da049c32c865b03321bc4297811d07b6066c3298647035218d43a585330a521b2c37087650242229c0f293f306720adc091815b08ee275450793930f56203c26384b313f9131e2638d4488ef14d41d0949708ee041c2d587ad284111de2c58b7c82b702dc23b853507420d342c58abf16de267c58b809f19f2056a2c5c4b3162a1a3455e45358a6a2d9c2598b648a6b226c5f684b317e911de503834d13dd086e05b8f011cfe3fd47f8844f0d2d07b623b81a5034e1bc4093865b028a4c0c3f886530c8e06a4002835f0d5e0794102820903da14d2093c6a9000b001409387590d12001400e86a7284e196c37881a70b1e0f0c3f881451a3218441024127a566049c3594003800628dc4f4407f86be0502002c0050a5e14cc193857d235e1a9c32386532552373c08e80e90a52162c03f8b8d043602744658a490eca04b439c899b020e092e1259001087e3ff2125c4450495086e29980050afa1a9c294807f171a194c0d8867b0c8e162c2c0876707020dfc1bd852f064e46bc9548dcf023a03a48ab87530c562edc40c821b05022044a19862e84371f4c0ef87ed028244c40a185a1043613fc9ec47ed9f96039c7b0407f800a15f432986470b1614bc2998327235e1a9c9548dcf023a03a4294915700fe1fb404e862b1032018c408c09d040e2214a1d87470dd620440778fca90332edc096876490233a0c73c8e7d10823a1a3f6c865257a081c004943a8e8b2c4c4ee8abb16b61a345ac407f800a15f432986470b1601fa317c7650d2e232c0968ef880ff14cc40c85290b0200143b3837b01d2373c4658c2d033d001629785330a52455c95485810dda1b843a18749258a1d1456286a7023a375c89b837d06f600143b2807f03f246ec19a8b1b119618bc445848a8c5f266c5248503025a1ce408390010497112c7fd407f813a372c03f40058b021a9c8ab80051b96484c03fc6850836011c246862f123100162c086a7226e0e6c56292c522ae001487a848b0d76092ca339265041100163158a0f1bae04748ab87650d2e02dc0b58f091e1e3c147838f030f6a140c00287ab00fe054a3a2c6e10dda1d248ab92a911ce1acc35d88848d2f282444e4695a56652442be81a689eb13d43ba8c4289eb13d414f83e110124aa45bd839d069a1a2c29487648ccf039c7ba464fa0ba52022cac299013e0f1c488456f8dda15f210dc4650c5e086a20ec52108390f1e1e38bb68a9f1a54350869d2159125642e84948a7b04543c6885113fe2a4c344801d0af61b443c244f58d121e32265c3a7112913261ad801c896b188400e44938762279a1c6c07309b50b7e5d18c950daa32d2165cba1165632bc36a8c8c845f00743ac8790845b103c117892283a72d0c52980c5134d05de510829114a504ce0998291146228e41a28a0a82672b0c4d483450c9d017618c8f74803b249c0e9801d026605dc2c784c900b9068e7ce818b205d017647b81ef0f1a2be4433880d0fe60b2c54982b90a8601741188907034608b2118c961094a2b32116ca71094a27020d1c86710221e8440687f30a46373c36581a3020a110c04d80f1010208c411642cb95f2219c406834d0a864acc6e793030c6a1b2c1658a31155a245453142cb9b9e1b2c9818af910ce20343f981a3021a29620f7c11510a105de0e981a68267249c0e981a7119a03d647b82991245017e81f8ff902923b0a00ec92703a61e345cf801c80bb1d9437d8696803b249c0e981a7003a1e342c783c31b9e069408a8ac500ba05142a1930301ea346409982a912de017c0628af4826713f408a87f10d960a340bb870b026614ac0f68b8308b507b60fc838c826704540998081134a2f5a099ca75148e199c5558af911fa0ae409941778e8603840728f4b1d8607e41c6941280bb1e3456281150fe2200c1b481770df61c9483c90c50bbe039476181f9211e017486584931f1e10f44cb90be82ef1e346e781610ea6168c0bb844303da14f42ca84ec83db110c2d181150a461f320bbcdcf022a21342d1836910061fc42c780bd02ee1c2c27d891720de4c2493681ed0596012c0f793c50a2e116a0f7c1ef04110b2e3a984cb23d6047c28f864b08a6196424541ed807a115c265898e82fb025c1cc417789f61fb40708f4a80bf26cc06289aa803b06943c6801d034e02f4073811515260f0c3b2812d00be1bec491885111ee22d46e7839f05722be452c86cb02670434481405f80be200c39283692149017e3f883c3116a05142a18dcf14a2017c819874523c1017e375817d23d6110a00ec01d034d016e47989f1142900761e1858f0f1a02f400e85a302c604543f8805f00b600f41068d1906d1016e08a87f106ee1e3402d80130b1e1d4c95985430c8e2f4423284430996159207ac3c3116a150c48b81ec80b70f0c2c7850100b634642b7820c80b7200c1b4820520c608348179141229a021c02d909f0bf210f407a90a080bf1fc41bb850102c61e340c6813902660b2c0bb82df10060da41029063041a45048a68087213e17e421e90a100be03d216fc3c30ea6)) (q (ReplayFast.packedGroup 6 0x4e645748cd3184d05be16782e7141e045c6218d951869045e46c857d11b2045c07486cb0f6a20cc3d887bd05ce283c0b78835186a04242ba84e30a8e468c5db842b2666152a0b7c16f16f5045e08b82cf85c2236208bcc351886045c62082e7141e0ebc2c5816f059e2a145bd8545076218845db411785ee140408b4303855a0704a4942f7860623a20b7c11711b214a462088d903362a14617816f05ce283c1d387b50fea1ec43de88d9187e1db408383511c06310c1b8858e82df23640b782e18a42045a0b7c11711b214a446c819b059a0b9c0b78a0f05ee15ec34483a70f7622243da88330fea1ec43de8c410da230d4542940127a20d448ff82e106e2380c26042f785ee26e462142f7862a0bdc0028c4285ef0c545db82b905ce283c1d382cd0f6a1fd446c8c41068a218417b816f0b1e30ca17bcc41062a2edc46c87b50fea1eac1738a0f020e0bdc33586cb01d2148461b4315976e1ed43fa82e7141e0c5462083c18da20bda167c2cf187d0b9e1e0824d17e50b3e3b68c42849b093446c83e1022e14a43fe424d859e0c5412688d9166e30fc1e4829505ce283c4c0915715d24d7404f891116f50b9e1678c3f062a150c4c0424d849a0b3e1678c26849b0b9c621824d03020f1c40e8c3e878f12bc6174315822e0c0e29488d8849b093462182e791b2045c3b885291881093646c8a85049a0a642c08199141e0b9c61f800518820d4c1818b7b077a44dc31a80a526ba309a052cdc106e60292181c299022e23641a7852118690b9e12688d9150a0664507811710124aa45bd83ff0b29093657488d907c2045c12685291645093646c915719a630fc126880885370a6c397873b201d0a6e8068735202d09361268005187d093625c8c2682df0674315411791b230e40b7829b141e09341738b7b15e206645db819d150a0f3c8de8bf30f7a0d1c405811706290b9e46c829b141e11dc0b7829b141e09349818c43075230e41fe8bf3069a51c41e587bd0eea202c61f8797062a2cdc1678401184d093614d8a0f1872236461a83fd17e609345bd849108ed093661c816f0536283c61a82e718860ff45f983a30ae64b5c26288d90b060eec1e382bf06b20664542815d0b3651c43df883110fe1fbc22e824d020a3f6c181905d0d961d7c26f863508da121c613424d879604ac9d9870b24f209321e3c2e71886236423b8bb7068e04b41e383a328e21a2c3e087bd051a1eac4058157062a01f41b2907c87fb0a6c50783c1833a2362173c8d903324aa45428b7b092213d214dc16f187223641738c43000a16049548c3f16f60e9c14d8c350aea4e9c44d86f70f6a1e8c3658bb70f562034074922b0ece2fcc574837d069a16ac2d7812327fe2cda14dc8d925522dec1d381072846498c6e38bf315d218d414d809f02d60ff448842e798720b9c5f983c1089e2dea29ac109279a4e9a227c8d9033614d454243c191b247dc3d887bd0336156454242e782de30e446c82e716f647dc3da8833077214bc61a42e78eea30fc1d783c1186a4e9c3d887b50f7a20cca388691150a1b2c3ad846b176e0b9c574932f114e2cda1e0c52f11b105be2b78bf3130230e4620844f141e15bc5f9862f07420f040b7816b184e334c04f8ae88783196c5bd862f11b216041d083530f6e1ed43d187e10fea203433a837306e2508436587630ece18d41e08ae905322daa33ac8d91a8a1dec5749157187d196e31788d90b020e841de88350ece30d4365857526f64e9a317c107021230d441a8b7a8adf113c5078c39188223642b78b7b020e0e9c1a8858b150a04aca1589a311ba0dc43d48c430fe6163e36b80e88b17066c46c456f91b215bc2bec19b150915be2278a0f0a6a30e22acd2eb185d14d6095859b11b2295459b87eb0f7e1e8c29a8c4301d220d43658559186914d652a8b3707a20d843f1924315d2041415688f8889f236422784f5833a2fca227c44f130111de0cc8a84889f310461c88d903322a141e5835328e21ef44058d4515d2455c27a8c3e862b351457442cf894a30ba115c8f313c507ae18485c50b8607b2093c41b235e15ba002c7590d12049c00e86750eb21a24093801d03d614bc00241eb8eb21a240938533003900163ac8689024e007495481eb04560c9c002815b96ee12cc31540058eb21a24093801d255207ac08e80050b0208ac3b3839b0afa194c193815b067e14cc294841b059e1ac41018a43089a11447fe430f9e063c1c2278e4c859f283c40c9497186908ae3a4815a843723cc509809f15d507b621a8013002a23fa0f5c7590d12049c00e91572552150c9598dcf03324c0c0ce86470dc207ac154881a83d70f0c0b0875303d5056e00286a90eb21a24093801d0d620aa433a81ed0a5e056c0cf86470eb21a24093801d22ae4aa43a981610786373c37081eb87be07ac2218f93043a08aa0f5d4610e25056e0f681eb0eb21a24093801d0a5e14cc00286a90c6a14a433a87650d620aa48ab92a9033204740ad821b11960b3c315830f025a40d42259038861f1d1408389f2859f3fc47fa8fcd089620620adc2cf02b62edc1a1834716c90b3e167834d0ed10b3e3a283471281056e3b28081016e0474125886508ee1b2c3a1815b059e232c37593f8859f0c540ff830f0e8a0a1c1678efa861f04b41878fd6862b3a1c7268e79062a0a1a23bcddb0e95) (q (ReplayFast.packedGroup 6 0x15f61de88ee87270a441c9456f82d21dda07ec38501f9158e222863886070d841814559916222e22a3c2af0cad0ffea4186da81bf0ffc06f451b8a361b0a18dc3830635150644981148a774aa408a421587b608521f5c39d12050aee1ad83ea81fb0aec07e4513875225521b6c2a906d9142e04a89cc869f0a641a744ff929a13fa284c94d102d13d6630877118c512fe26484bf09bf2d543b88b56899331fc3b88c80897f12fc30184c195661dc455a44bf961e1dc458844b58ae615ec4e84313a1461a64850405d896a01747bf83111f650176189805c896b3e5c7cd44ab820e04a443e853f2929129e89b886f0ec5124610983b307aa0e62243c6330ac902060408116837f12ac08b410f837e043a242c6cd120a3ac223bc90901de5132141c28315e508ae5b0822a828f051c9dc8eee88db13cc48e4469a0de1192125c52d242613ec08b92e50495117e984843688831104503445d8212302222dc6170139113e3bd8a5b14fd11060848c0c884f13aca15441f84da27ba20cd0fd0be6107a1ffc58102290b3e95982ce87fb17bc8dd43cfa51e4a541404237884e045a03cc35b05660f4c0f783a7020e05ac3da87ab04be29341be86410a62045c03c8993010207d4935815905aa3bea05cc1ef074e041c0b4805b02d61eec44480b706b608dc78081a106a202e400282b3114e3bfc491829115da378c4d74237924607bc083835b079e02e40b4805b0a6208da05cca0b159a02e44dc8ad6879f07bc0b4805b016e0d4427d8f48861f07bc083816900b602dc1a88689022a069c08e8f01061e3c3436884c8861f05a408a811d03de041c05b805b034e0d44780872d0d1219c43ac84c8856305a41ad82b107662b72177c96d1a490b0e34484b485570a449df4273843e08de0b48107022e069c1d3816b0f6a1eac25f823704e612cc566423782d2045408381a705661a240d083d7074e05ac3dd8889000a0d9c12f807906fa222c11b801d114e1904576926b0b6108de0b4857b055501e60b48115020e045c0d38367056608341058dcb05861aac03c82368587372c540943b00920c3a155c88b0556221403581f524d6117a155c88b0586117c784875b007e11a47864273a916041c0b4808104e6027c06687b50f5612fc56b81a1055626a4148937d018a2582161d19724d50aae1ea82b3079e07741ad896d05020dfc5df4273820e289c50591f71eba12fa11bc107022a020446f884d046e027c2558a1a846f396472d84411cb908be0838109158107660ec8c950daa2e8a0ecc6cf0da22e520e5cb09084504e6136888c803f1a2409c801f0b4208ba00fc1cb02721f9c241865d003e045c34481d9045e0f740cc946700c245140ca85c708b5076615485cc83971f9c23e84850caa058c2d182a90395033e32a80cf023104e63f3848308fa121432e8655003e119c0b1819b055604e42d181cb8b9a033c1914139832e0aac08b868907ba1bec392813908b600ec2e380b104320a040fd81f5046e431485c808b04e642fa09cd467055604962e69144819f2534a0b4061a2621bac058401f87ba058c21e8139019e007c1e7819b06d2089403084350e4a14e40cc82c3024a046420c926523e2011c04e41258cf64c82030c3dd087a04e406782a9079e150400f819b06d204940b1822508ce09741fe867b04fa09dc17182070b8e021c93580410496122c8b68119110e062c1778a4900c22c6421f844521ad018634087c90f9e1a0c8b781cb10ee01840ec8dfd0c0243321fec2a90d610f3e344822f0d12007400f8115067e065c0c0853d0ac628d42bd808105a3390c08393ae803f007c09c80bd07ba058c11b819b126208949ae819905a20d4c1a584ab17510b4616889f714050b4604082d109563002168c34712662b4c14c93be846f200c0cb81150a7a2aa41a18a34803f007c1548139019e10f40439265008208dc49b80ed1e8a11147a1424d8bb2325200fc2a9087a1334126801e827304e4168819b087a14ea168c139087a0f740b182a9079e200c498822505a10f3e09c843d05520f740b183cf06d2089408a82d18b4206640ca91310dd602c416843cf827210f41548b8d07ba068c2d0819511960f3a0d1c689045d04e61548138828f03940708e56827304e40cc81970a861e4209cc3dd0b464f1409c843d132a058c0a383dd278a048c1ff819b027210f44ca83fd034624c49ae8a51010e499402081c709161b2c922863514da2c6c39b84ab01c2287c66e8c7c834710f41e792650346102607380ed1ddd068e79a80e103450f3e36683ce87ff1a240c0801d022a069c29e8563155228d4040834324810ff61ee93c502461a240c0833f07fa0da40cd8197003a14f42b18a35010249021fec3dd278a04e421e899502c608941fe4147813a051c28784a687fb0f749e28139087a0ff41ff808687fb0f7409281150afe4f140b1891d07fa02c423181470a250ffe01d804114da039c0708f37087e3ce21fec91d008e0ff407780e5089a3e7a1fec3fd01ce3ad421f8eb287fb39bc21f8e6c879f3ac4223909e86b30d64a4043c9961210821e3c07709b50d16238846f1e81027622d809d022d0c56204811685ef142c2a3850885cf0da410242e187762d2a126c451088e42ea08bc24d022e2fca167d139023905be08389b0822f0b3c08b82e7141e05bc61a81091a82) (ReplayFast.packedGroup 6 0x6fa051c107019a1ed43d58003013e028c47440b980060664446835300062c44520861b069e041c3da8c970f5614b41f540a386a2041c24f8159181614b4040405b8336000e05181970f1a0acc177813701461e340cb89ff00b604dc051878d056603d408a819713fe02e4001948b0352069c0f741a98b0a104c30186ad0ab611842db8bf90d0d069e491809f04e503d607a81371245064e310878c826f028c0cb835b076625ca07ac0a3032e27fc04f83ab06b618d405c81ef03521edc3f0884f0a9603d41a889a912da077412b8adc81eb028c0cb89ff075618d404f81a90f6e1f84427854b0da2045410f835b01ea04dc0518197081e0d6c4b68408826f0d6c426840f12da039c7b340f5813e087c8f440a38172000c1ed81630f1a200c47b81a7124603d409b8753045a18d432c88e10146029447a89ff081e07741b682a90a16064c135c4ed1b9d08b69d68136835327fc36886b8834f02e43c681a726a21e4209bc7910173000c09b9423124e04dc05c83750f1902e61168137032e27fc491878d081e1f8c14887bb11120acc1d7857b06ba128405c4137835223dc116813712460a3c20741378f1a0014493811510a223dc09b822d151a06a4433880d0fbe248c207863111c108b6453878c826f1e34453878d0352248c54688f7022a0ac46a2880b0fca20341bb8003081e08b410889ff026e06d41dc935904d50ee6062871c866f1ac435986550f12221209bc35f0b1212243a586f309ee13ec19b837d058a05fc0568815015204dc1dc433787b6190419a833703ca04c40598119102a123a1dcd3010b1506a63c68079034e19741df80af055e151c0d4422d845a2142119c11f04662c02158c34d10a108ce16286e280071e342c787590de227fc25a83af022a000c08e821705664ddc3db87b50f761f84419888904661bbc158423385660f841d7835d06ea15b42c881ef0772284411982b1a4b21d7a119c09f03de0acc3ad82b104660b547f442b18eb21bbc15981ef05621b54508829107ae297a40ed14501391bc60cb82168b1f085c4dc8926873b0e743d487ab0fe6203c41543eb8102056210bc11510a223dc0d383eb042e1e442a1807887d729643ac81a50f22043436a881d114e0d7c54686f107d6163c15b8837108a0ee43b2481d95261a2400e88f7103a29641d485730552043492c8a44903b2a4c57c82b907d71bc452c86d5021a0faa40dc073013918de432863689e313c4878448782fa121a40ccf3501c23e720f6c1ed0b8a0c2240bc03710aa204689a87cb116e16aa368c6d113fd20261c0837f06f6081c171820a900315fc95746258c4a4a5a34dc69b21a91ab6356878c8ffb1ff4225843f21b91ff686a8445219d1fc625e811718b91fbe00891ac806700cc3b889448fcf0d1c5e5442f80ca10ba3b7c1bf0edd1f6e0df8c788f9f1ac41c6809c8f8b3a142228e8286e30dc4226844b1d790dc675c845121690cb6226904282df04ac2cd816f020e0d444d1832d06e21ea439793fc873f0d4c1cf47ad8a66122c2aa830901391e7e3e28ab48f3b2acc3c2c77b14fd1dde36585408ed3426c9628ee3223118ae2268ed6894f28f44f6417d82fa15920d5c5c50b7206ac253447393be04744978ff688e318ac64e434588e211cc1a24763821204344dd4745945a041c39ccb93021227b2117c22f13a9117622e8a028dc333744c28a068c6f0e5c94186368da3041c0f74237846e0bda2d9c4ff23521d2a2c3c97b090902e615989f1016e02e222ac2b30f190f5e4538a4c861f103498e425786f6499a118c49709323eba05cc0b91e76111422584511e723cdc22a8e54817302e41eb85b30a62065c37080031dfd02e659e873880f32384252871c80b70c3c08a80b700b607bc1598689020e3bfc08e858704ae02e403c82308b0f02dc02d81ef003a161c96183430f0a3cd4368836704610c3e18789af094a26b2187c2911245095e0f7830f017226e436882568e73074c46147078d164a7a12bcad1094a272210bc005124d08563a585310e0d06a612b821706be06a410a471383c60a92388c53114b11bee0cb86f78a7a1c5a177c62106fe0bba378c295081d1b860cb811502391b6e08b81bf159d142604e852f0841132e13f85088267045420781330522275451c8a3114161b4415c84ca8daf1c5c42886d1124d1b36766843f1da91b165d585408b6b1ac435985b5258a46bc04e46c38432084c05846af8d8a1c8233ad2550ce91aae3558299052a2ada355cadb05222cb234bc2cb053e24ba315c62b17c51a2e341867990a610f233ac865067119ae30083190e621adc38888750fb6008232dc17521d1195e00484208c871dec5fd463991c21dec62e877122ae318a319c69d209918be76d844721bd18ae3868cb08c4732844008c0e8c3f0044a3388da8c37290447d8b108c074aec97b811c8aaf0304078879f0f3a14fc2ab45f398c232d43218b0e8a1319e4284439f873e1a2a2e3c6a7225116c68d285a28b5f1af44da443d887a187a2d5c43d2541169621e91b4885b10f421645a3887a4742259c43d0c45045e2598116895312a408b44bd897a045a226c44d022d112e2258116888f111c08b4445888a045a21fc43f022d114622881168b2b186c08b458f873a1692141c8f305050f3e8ad83ce86b30afc1ac44958c0212522c5c3db11ad)))) (q (q (ReplayFast.packedGroup 6 0x4b40958a67128606763b88a7683273a34077902e82bb000c00b80ad028a0da449882a1014e066492f8476828b0a840538145015f000c10980af0a6614a45c6809c828b000c29485330a5e0a84053925b0b6a1fc2057c0030a6614bc1df815d009602bc49d40a7800600f400b80ad0332248415080a70a66149c041852d06d21d940a08205038a05140c98f9301a60a120c9c003007a19c40cc8017028202b43b283691262051408f872527b206c408a414580060da449883bf291e093c3598145205e0c4c53941458ce21a5c81e90c70d3e29ca053c0030542248400b80ad077e084c10f883d010e46b41428281002a01b4053925b131a05141b48747040214a404587650326065c71887c9087e1a0c8239093004243820cbd04321b2140c8664193889611147da80e7214d051600183bf24b6523c13186b30fe1029e0018385002a248401e8017015a047c297852109de13ec1b487250d920a8410281c503622302037c9bf236e4ec201ec017015a01bc1b480a7028a000c01e83bf0a42149c0438015122e523c13192b2828b000c05683691262455c0cc8765054204563928141022a40fc8528a67053e29ca08ac14110e211c454e829f205d029e00b80ad00de0da4150820a80df01bc05380030b9e183c9818199086224845c28272814f000c03785cf0b860fdc98187530b06058429485a703d901be00183f7260613f495983bf0b063464299809d007a021c00a891704c6523a00bc003042606641ec811507ee064c98185cf09fa005c01e94310516183c04e40178006064c08a85cf0e364c0c959834107b20efc1098583002e029ca478249050201bc0a24193800604541a083d902c2084c1df858312421b640c9866100060d0449086d927b60fdc150915704260f6405c83cf11020ce40ce83bf00ce065c6d3419d877e09441008197800602744b384188327000c0378e250a42029a08ac11524b6003a0bcc79f14fd0576001852f0a66096208ac921022a0574001816107b20efc00786630a5e08ca0bbd1c526dd05761af8115815a003c20088c081e314b400140b98a42000a056c19d000501e6947809c803b4dcc0ac40038006068415b8003124a2c1c38e80c302ba1e34344801d0eb21d3c05c8079022a068c49c8a930e2e1b5c4918851160a14f41d287bf0f8602b43f9879b0f420b74110822301e102e60d18003167a02e2099c2271109000e0e181a3032e000c37b40b980f21e340d182b3042a04cc05c840f02f2064c001819713fe15ec0f78e430f6a1fd40e9821102ed074e50583c11461064e10a892482f31e34344801d0616000c12f8178817308543c6800503a62bb452980b9032626b20e9c78d03460acc0e980031499074e16d878d0d12007410a807903a628840c98a1a83a70b6c0d181ef06860ae41e6878d0d12007409982b304221fdc4ff819701ae074c1b38f9c85b71e34344801d034604cc10a8079056628c452b8211032e27fc2bd8177813e49640034133842a01e40d1878d0d1205dc00181970da200740e18132842b085420783d10f1a1a2400e874f02ba01e408a8a931296248c428837926650ade3c68b490345097e0d182c3034108560c0878d03460acc3ff407980f21e340d182b300061ffa107c4091031069635885d3013901e63c68079034625d415983b304be0e1ca03936706ce1a2400e8759022a2f344b486b10b8a183410a86da80f3069403c41b79d36039c0768f7f1f5a3c820d2c78d0d1200740d18115034a21441d481a112721d3c159925b0f321004a038105036e103c1078a9305b6057449241a58df6068e0d181a4842f180438341a38f1a085c00181a2842f06940e1c78d0d12000c00e8a930e3a064e3c6819313fe065c10b8531037d064e0f782b9068647fc38881be82f324b40018a9882272cbc55840ad815a0ed40ce8192815b03bc0cb819d015a044c22a814102f201f43c686b301ca03ac7b98f150f9e120ca0c4113833a02b408a819702260d6c0bc814103861e34156807d040e03bc07586b315023c520e1c0ad032e0d6c0a0819d02f20ab41b680ef01ca1ac43e98f728227067405681c30a6e0ab40ce8115015a020403e82c3032e0db43eb820b06ee0ee40a78939001e0adc089884706e90ee6242899908ed0dde03e814d02f2121423b800f03c6478a089c11302ea389448e42b781de3f2c07581751e29070e040853100fa0ed41568367041a082c0e1836d04be231ca27837682ff067422a40ad815a0674161811502fe020429586ef0ce2115407780e51f4502b6056817f8a460202056c0ad0a560202056c19d022a115403e8197056e0ee42c683b5032e496c0bf80ad23b201c43c680c703a2228215bc97907aa067408a82c30dde115403e83b5032e05841b6868907724cec59286b30d620074a18833f0c6a24d413b827d10a20ddc4b188a10a2206dc0008a81142e0e642b382b70a250ee67c9891701a50dde0e5809c86eb03940778f6486db06743c642c3876a1d640ce82c30f190bbe49081df00490ac604a808d0ff10a3e3978735209d09ce1508cc0845b131440941c989ea2fea0d4c73d05bd069e2cd9108826f43a493540f5839222ea019c03312b902e652980031585028e03285b080b7000c0cc805b0146300c05c8c7c8147028c05c8cb48147016c0018b71183e2b8c50280a30a4e) (ReplayFast.packedGroup 6 0x7e412583a90372400223ac11d08e30e94125c4bd129109260d781a10492064c3f74249834209243f88193082606bc0a083d30342092a124c193082606bc0a083d303420924125c2b3271e0df496e809c8493064c20981af02824e2c0d78011015a068430f824b01d21bb48838248882706bc0d0841288bf09b4590841e88ab06bc0d991bb242616f42dc872b0e9510de39c82cd021a1d12219c3a502960b72217c1b50671107639782de8837405482a81491dc9106635986b111ce2c24308894d08fe19ba200c401079d104e0d9905d041200440a083310d0a1d2a1dac3b5088e114485d4401880205240a78447206d103e2818409888a3a4a200c3cf076a052c1fbce93088a3a421f0cecf0e5a187442a87cb234e1a041da87491da50f3e3e283cf088e40021ebc74b05f2218a1e8ce5b01c239ba1e7c4510f890f3623c91ae865b0cb4671844b19b50cb6228844d1c250ae615c845106590f06a458475016d0ee61fd8a32876b3aec2228ebc84cf099c21f844b2175099e85a8445216508864ac8cb483871b7c1134053a57a1ac2010c02100a63b442228ed680a7114422390dc80430084225862a8053002400992b319a602c2010c22104ce38cc1da83b9229e425c41491071bb6413402980210faa1f2c1e081c30a1a02e40a4848120ba402c7ab908516ea00a42eb85b9037a10dc16689168783441c826830909f2052480543b984ce4352110c26721aa227c1108009086e16e405c841a876b3b5c133c4511d92099c05c889704ce02e482e8ea50bbe145c74a851500a614340d781c30a02339c41484811cbe453c0188eaf00421f543e581bd059a19ac770923308bd099e4328eaf061206cc27b8ee110d639cc8838ddb258a3a540298edf06321cc4133849b17861da459f4309886a0c242dc8656876711642df42d580da49947b680e11e0d06e67f6842503f207fc1018fdf1fca3fd41d2860b242601048d68305201a20f47e985e905aa3db483084990faa1f643e58827210206e42178031043e3c1c4458199025629721d4c4451fd63f447f181ff04060e947ee8ff32426177c4c584bd09290e961d2844508963fea1d2d001087e3ff2175c4c91809029e05382eb0896111486942eb87120104053921305d646ec92e85d700a60e948728699075242fc39f91ad010e412c035849521290ea60208203215620f40738fbc874b111405342eb814e11141c48041107a029c27c83a5242643947de86a10bb61cec175904b029642fc10181fb21564254300949e874b11148044389814e11142288ed4814f438405384471db9029e1c490e1014e10fc86c40a79c7638e4020893d015e029a1c4d0e100a610fc86c8041242643bc1c49051010e20f40358fc321321a543ad83a50406431419c874b06221cf45f243a581ce42ba1c4c43f05d643621bcc6cd089a111c86943778dbe0da21bad2c1166a4b04031833886db1fa464b40d1828a03421a1c35f0dd50d060a2913682df31fc6388a2302de2e2a18bcffd08a23a02167c145059d0a4e35b829286270c4c225843f21bd0c4e868844521ad0bbe8548445214d0b76820844520850b6e78c843f1e350ae6747844b1d250ade76d844b1d950ac60fc833485430cfc10242938e62181a145c0b1016e0244119428595be027c5004281895e317213dc11502ce444213cc209041a0aa48a0421b8436274c369822a84e709cc07780ed1cc109ce79e80eb1d6d098e77a80eb1ce9000e158800284bf20040014259a276000a125c7ad000509262848002846741b40014227a2ce000a111c24b0005088620e8002824f049c001421592ce000a109c389000503a6074800283df523c00141ed9bae000a0f0d1570005074e3fd8002838b1fe400141c38b3e000a0d9c52f000506be29480028347149c00141a18a66000a0cdc5a1000506660cc80028327066c001418f8b52000a0aec583000505162c08002822b15fc00140af8b4e000a053c29324b9025681980e71efd01e603c844d08963b7203cd0d908a23b32037c7570ea6063a01ec565086612b200bc003002e0efc2c1892103ba077c01e840100de167c03c80952672172c3aa80a70a42192c08f40a780061d542e5859f08020efc2c1948f0c9602aa04ac3170e2a025203cc00300de00f48ab801703be24841df85210a52029c33893d90156047ca47406f800600f42008017077e01bc48781f5100e01e2037c017007a077c1df80ab0542084c053806f2791029e0f081b3012b23c40d7406f84f61ac201ec003007a005c0ef82a1124214cc04387f1015e496a01ec003002e077c15081dd124202b41df821303320584498836900de02542ad855d073209e449584d1007902560018199015a0a8400b81dd03c2077c49083bf0b060254922876711810256001836912620efc2c18161012a05048a4859f291e23043a9859c812b000c01e859f0a3e149c04384cc80df000c00b81dd015a0da449881df05420efc109858302c20e141c8864d00de25ac17780ab0dce02544b8406f80060a8449083bf0332523c92d803d0a42149c037808706e100f608a8764802f000c053803d002e02b41df821303320a840a2893106d2057492d81a1131a064c290867101023ae473f8ec1022e137449786391929064e001925b033205040c981170e45068600183691262149c3b281410326)) (q (ReplayFast.packedGroup 6 0x252421b877513bd06160dc823904e203240d082030e9206bc0d988e902b606d41b2835f040209540c2804106261ff411583a509161d6c16b812d1681061606481a104060d7c0ad8087002a0614137854e830b06bc0c24271847206e40d7803b04e2061647480c9034207ec1018747014e1d240d781b302b606d441e836504022e8404582752376175c2dc85bb0cfa061416e810d19210b7680990071fce194480641858d6e0b643f68503025a3f8c8028feb030a400a13ac31305b20e92138c03b01920684101854f02b6021c1af801504df06bc47481a104de066c3dc80d884730684010869d037203240d080210e9202040df8c790eb618bc2228ed2839f1314084816d0aea073a0f5ca1d18ce31e41d785d8837306bc53781a1035e06cc18481a100421a7406487490372114415b875b03421f6a0dcc1a100421a7406487490fb61d6c86b844d056d06d606481a103660d9411c415b819206840d7835f1195032606481b9034206bc0d9815b013a0dc44328765220e0ae40a5814d025604b423a8435213643a40cc833914f1056e0d080c9035e056c537826704e20d340f5822b00d206cc9589265010e232c1d2848b007e00440cc82750e960c140da84e517421dd421b427584e2068406481af02b629bc13381eb04564ac41f28069010e00440cc9265038a118446583db09160d3403e81b30e8609d44f78535172909d629d81d70dca19fc26b827484e307ac06481a1035e056c537822b00d206e40d992b124ca021c46583a5038a122c01f801107b606644ef81c7057e22a4372936b0ba907ae0d78a6f035e0684064815b037206cc133814b074a08e429d81eb00d643a432d81990eca122c0bc8123085e09c20f5c1a10192099c0a5926b0749056e0c7815a82c729cc5e981291545056e19681a1035e056c0d982dd02c6066c0f542dd866e0b740d081af02b606e484d886506721d940968a970ec905e60bc8622865b06840ad81af019229bc196433782b60c3e0d0910685bb06840d7815b019229bc15c415b81920684133815b037206bc0d98765013a06fc115812b02960e9409b8199022e2a1a115c22b05b90ad65f182b514cd0bee7f8843f1fe50be60d9853b1b9e0472129c6eb0282066405d4237837e073608b8c4882b707340d7815b002206848d6415b819206840d98199039a04dc11b815b074908de0d081af039a232c8d6803f0366066409b818d031e032429d81c711520c6c33f81d704d21b940fc81e50baa1ff43598252839b0274064c1a10366092406485bf28a21e2c1e7840102b6066420940c9819206cc0e691bb0b7216ec2f7891f1611073606481a1036641740e686a9046e08220e6c0c9000a06840d9905d039a19742e3820c839b06840d9905d0412032435981af031e02bc19b81a103660732160c44708a2411a138c1bf14d508de064818f015e0cdc0d081af036649741e685ef009608dc2e293b7081a0be423f42378c9216cc08c41cd84e21844343921f0b760c3a064c1a1036641740dc80c924261d2c38581cd060a518c08281b3237617bc0d08041107a01f405781af0eca021c8d6806b032a2c7c1378a7317c6054c3d387bd107246f411b8a94856b1dd453b426f89521a845358632839b06cc06491bb0bde0684020826f235a0732137c1b30342032411c91bb269a0924020905d03722e8404381bf08662ffc6338c79040a0d3408686d5051a0e741f54239922e49aa0e6c087122e1a8434e82fa819303240e68249034206e40d781b308023e3408e8f93122e06641b780d30eca05e4040840907a10736064824903420ed40d981b90bc6104c1e7819913be0d340df8b8a819309240d0818f015e0cdc0d9905d035e03244548305080249fc1eb86850dca00440c686eb08c215ac8be40c9819208e40d080af066e06cc0dc804b21d2472ca2f842100360b0432781cd0706120415a80d5123908e612481a1015e06cc82e81b9035e11dc064826f0d0a0c14a3189cb047109be025840113ea1baa11cc209041a09bc0cf40c9834206bc0d9905d04720eec2108359019249fa23bc24903420ed40d981b908ee012c08e925d06de005c0108483069a2e843ba81bf1711120e0df8bff180618f456c44778492068423b8413080111de0d08249079e0ed40d9905d037206644ef8347069a06fc4fa8b5c82f304ac0bc443380d601d4200433783723602124c1af0366068418441b9834206bc0d98337061206e412481a1057206e40d081b3086614ec1b8814b029a115423ace8108963a1222ac0ad023910ce0c981af11d22a740d081af066e06cc31b87dc866f06e404e81a1036641740dc82490802451c05682db823a472c1d89360837306840d781b3037202b409b83a9066e06bc0d081b9075206cc056813704921154035820520ba11d41d282670d66052c2198a8105b51156932808700820e94133814b08660b6e16d844b01da40c21d4c06d10ca264a0dcc1b9034206bc0d982b3075202b422a8a6f08e90ea605681af034206cc09b8a6f066f09240d081b3264e46ec1d28267029610cc115c44b087e411a0dcc24907a606e49ca81f9085506e60d080ad2716222c1e98249119206bc33a8193036604740dc8a83117e07d403593810116021c02083a504ce11d40a582d3066e08ac16d41b9815a06cc08e8249034206bc33a828d0566) (q (ReplayFast.packedGroup 6 0x2a6c6388081025608dc5c583510822055c5e387a90c8a22b431087a314460edc8fb861a846f029405c8193153631c409582b305a61cb42158a550e4a2f140a080d712be3dfa0e6ca6b0e4d029660280a505a61cb40e6819914460bac16981e126ba196457b8b8b013e0a641a7891118d212dc4a341cd833e0b4c16c80a585a61cb405282eb03320b4c0f082370346301457b8a9b07f60a641cf40a585a60294078808105de20d41878a2318922e2c2bc82d0814b0b4c39682eb05a607840e681a3180a31245118af718e20d4c14c82f9014a0c5e31a8258861f0d4c1a88b688613288c6348c810d9e1d346ca42f9944631a418f8b8a85b31cb416c42ef85a61cb417542dd86b60dd216cc54305d50b4e0028c7e851331246388c6927660a241e58a23015a301212ec193028108ee1c38868843f0784007892906d104fe287813e81f308ec07c9274842f0d3444641bd911a041c4c3408d980a30742518bfa8077015c74d845908ae411482585ff00763bac790403b80ae3a6c22b904b0bfe116482285dd00ce00ec0468025037a10f4812885303ea1a0c8168dfd04ba4f8a0dec217209617fc2ef81bd1d36116482280390d42181421e8eeb08ce21544298f210f9646c47188055043e482c7bf421788ae414474d81bd8d42015e22881a3037a40942ef8057087a09843008216837b01f416e905708a2015c39d84b280af01f402b902505ba03940de8f7e842f40b4947904a837b001407580ef1e4240cc022808d048602c46e780ad0332035c15488c080af21543e5845101e201f42ef802d037a0b340758f211f1a3f5c16982d9207e415c74d82dd204a177c22880050d4203bc81983f306d20c2c0fb902d00ae085a16ece9b05ba07f4077903285bb414422880f1207e053c7eb82fd1f1a03ac79042d7937e512c3758f2101d63a6a0aac4c50aea042440981cf09c220dc3d787bb02aa4ddc6a0812d15962eb40508cd3174d0b063b9822d0de9056e4df80f1104503860cf81a308ae1164078800512621ca416080e11eaa3d3c16b86b302b63cec07382ef1de50b5e0ff81f91e5a3ccc91e860b01461f5425291350f2903860d180f108ae067c16080e105f20aa40fc82d71f7613cc16e42f9800a038407689310d663e84177815b83ca056a177c88505ba005c27942d7800a068c07080f108b20b04498819f055207e417782d71f6d0bbe0fc81ff055200140d180e101e2067c160872905ba13cc0458f9911a2444c91e42dd800a24c422181ef0ce206a449f849d1f810b5e2798847127e07ba160c765033e01f415cc0050e8230841a683e3111a2984695844302561f0408293ca856f021453442b5837623b4390428189363ea213ac0d700663dd439184a514d509c6a2d85d884df11fc2114263928616b45524255945630246498afb189a12c45a3424b9e0e1cec786424986a20d345fb42399f563ec439d82de83d706e44ec80c5143d06e64ea8a030f0627620dac09f15f506ce1a9834d13d506be5198a41145e34444f741a18af615dc50c41979d2603947bd41799cca03ac773415f8a4a0d1c143415b83ba25a2093c11509190326317844508a23b4a03fc1bd22e610f203cc0e101d639da03bc03304c501ce362825880a700fc63d8021007f1294140402189723122002c0c90e921d1c0d081af0e5a01fc3448021007e21940298079000a049c15c8451056e01cc18c8076824f0c3c01f40778d6e17f4387882d10b219da039c44b1d5100160648021000a06bc0d0807f007e014c0408ec6800b06840d7803f086a01fc00281af11d2068401080c9007e014c057874700f2219403b8073057211347568e71063204ac9628ed909362a6c91b8bc680a7080c0368052807f00840d080c9013a06d41d2803f0e920c4c3a3872d02b610fc26e90e10d6e181c093415b8192008404e815b007e01fc0028747035e065c4744127807e0084064809d00fe00143a381a1035e23a40ad8197040210fc83f403f83421114064874900420684189809d040601fc34487470e5a112c04e90d305de17f42ed861d10aa214c3e58683007e07ec41e909102be3ed201fc03b007e3d34832907a804303243a381b3034201fc0bc82490712417434487490e5a06e409384450bfa3b4c75185db0cee0f8442b83cf111e012c92e80210eb61e02093c07f049203240dc81b302f23b3c06481b3034205e409383c924ba1084154939d0d51049e06483670e8e06841c481af024e103c3b241b9834202020c2c19b032905e610183fd0d65049e06481af068501fe0648749034206cc03f8753028a346429d869505f2373c1c08179024e117c92e8009001a17bc8dd83cd079e02bc514847e82f303243a4807f1b9e0be429d81a1035e06cc0bc8a6f08e105e60bc824b08e905e603e844d04960c5a03fc1a1010206840d980c900fe06fc0cc833f097a07aa03fc1b9035e29bc0c281a1035e06e40d9823924ba095403f8179057101fe06481af00fd09561b380c8847306840d78009086906e60c282390342032404e81b324ba012c1e7886d079a26fc0d780af04aa09bc0c98365037109be0d080c9013a012c1e781b3035e0044137817906c60d7454e885a84df0b041fb4255801a2a2c4528a168473061406481a1035e06cc1fe88e902b606d41b2835f06ce08ac1d2812b025a06e40cc82b48373) (ReplayFast.packedGroup 6 0xd2c5f1418381121db4046834b06a22fa45b181ed058620d452a863513f62f3c59481090aea0a5c0668ad519a612e45de40cd8422027c2af4089800e022405fc1a3097902261a9833f183a064c1e98351156202b45d08a3b271610ac15f8b0d051a152c108809f075603042ab8183029e1ec40664007811202fc39e873706960d440d380ad038e064c3b68007044627bc4e38a41085620d42a58701145d088e396938b044618ec5648a4f106a166c095826715f9088e3b6872d0756037c1358b2f174a10ac111854a84d70edc99d854b04d620d41118a6484d72a7c111c6930725001e4748b97077207b441a842b2716152c31a8c85051a2c0c2ba8211013e001a0e3cba1193a064c215872d038e324441a8113147632cc9c5854b115618fa0e3c1c70b3604ac1338a3a838f270c06f938b0756292a0d3cbe30eda2f645b18be914aa064c41a8b2914f21c045e740df905e1a4205fc08d017e1cb419f82b30e4a0f4c1fa837d0476100c30688e512d1032e35e80c9a1621aa205fc7410e6e02fc04681e1067e0acca4583b7069602b41fa80b707a60a1c7ad40bf8e7a1cdc3a0872d017e023415988e9069602b40c980c90856032a064c0c9179d032e33890ee819329e44fd812b0b36099a05fc08d0e6e0cfc15980bf07a60fd41be877901e24b7405340bf869623a40c987370e82097453c812b20a102361a8834b06a61cf439b8741067e2ebc5b98089011a02fc065872d03461c7c05c82bf0a2a14646b381a701be03220d3d13d0b76234a06fc313038e41741e481f90e31032e39b835306962ebc044833f0346029c28b9298817f02e460682bf03464d74039857d17f61c7c18a90d8811b22bc2a086e904b217b441a82bf034615f405f871f0cbe023205fcc1d1106032c3c480be819722f419c8a7f0a2e0de42e880cb044502261a9834b175e0d445b982bf0e7a1cb419f8c0f011220fc3e380df1ace2ccc13588af0a821ba405181a684d72ccc41f87c7107620c41358c0d0d22281c0cc81a684d720d41358c22834f1fac53f40df811220fc3e3883b10620d4c1a58baf06a22dcc39e873701be29fc60792eb1809037e6078199140e1a446068835115e0b54611408986a6303c1a58baf06a22dcc39e87370e821cb419f8089115e30742a086e9106a303406f81990146281c09182670b32301206fc785089e069a051c3db185634b2044cc0f175e0afc19f830d1ace2ccc051814d025629fc0cc83db1a5a281c0c29395017a02240f285cb0d7a037c7148c2305562b92051cc0f05ee0b4c828904f01e21af49398c0d011217e4884902b0b32028a186cc0f02460b4c0788c0d221214fc2cd8a7f0332281c220869105aa20dc61187bb26ba0784982939915e50b56607812304d60b4c0788c0d2212166c53f81992706281a135c83b107e1e8c3e3826b140e066453f92eb014909ae9bb87e3020a075c5724267903e1a42115c4df1661088e7de843f1f71066e043804103363e9c2258faa8337021c020926b03363da421f844b05aa3daa0cdc0870082052c7bb844b1ef500a6169802882c71e74558402980521fc2083c8b3154d00a60028539013a0b4c01481990326058c11592b1074a230441a810682c700a40b183db033602740cc82d302460654033883d24d60e9496381dd163e041e25e8ba1020e28ea0b1c029000a14e40c982d3066e20d44604029813a0b4c00285390fde08ac0148765065a13ec1d2814b04ce0d6c4678162805302743f7822b05a600140958113013a1fbc11580af000a14e4014826b033e03a4111814b04ce0d6c54e426b861a110a014ccd30ea64994014888b08fa05841354337800a24c41b48266865b1d9407488e8863339ec74f814b1d110c3e1a989e086131d94a4588e885f33d6c78e85031ea90bbe28184991f650bae333902e859725241658fee80f301e477b80e51cc506960d286b28513084c0cf41f387de154a07ac0f518ba001414441a1842a17c40f9944f227e479207ac2d90566260c00284030d6603d417585ed23ca068490486ff0eaa124490f41a181e20b4a07ac2d905661acc2018193000a183405681a101721c9415a80f512d1068616c82ef05661acc31a8c631432313c0d083af1b2a44745d842eb85d60bbe0028c6085d70b6415986b308060b4c07880ad05d604741b08a5508560c0c9eb91e485d70b6416980f1015a0bac14d802316ed0bae36e80b705360c0c5bb403b807641420ddc36108a904ce0dd813280470acc1b0802305660ec41fa83850a92479c20142d9800a0722169c1bf01490a26630876d18c507562ef81d4846f04544a6914501660054230937e8253430c094873721d907363be8c6082a3129c38189e513d504a60c9895d1f7d02960948c71014a0acc0e68b8b08562f1c11b8c6905a6064c28e8a9a82530b4c05282b3039a2e2c2158bc7069608dc63481a3015a288c084819315360204094854502a20eac64081e115ed073611b8c69014a0acc16982d903461acc638840311ce18d46888c81291603a41db81930ca616bc99d8a9b178a05040e68da105110b6605282d3015a288c16c8ddb220e453c0c98a9b09562f1c36f862085b30b6411b82cd014a0b4c056811d144631a4086835105f60d6c5e384ab03262a6a16cc0a5046e0b4c05684070b260c2211bc0a50172064c07882b305a6))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c157828d030e0bcc53f81f10696053473e4045855e02dc0ba82d3013a0aa40cc93290d12015c2ee843d10aa011473c80e51ec1011605782af016e0aa40cc932928c22f441598d8105a6071c44c8065008a02d404885652882451202bce8f206a053c7e74039867e07f402b80391d1e03947bb403985520acc16980050d12177421e8855226a019401c81c70b56109c0c3838680cb3a240728f6e80af07f40fb82b305a60014344812b025a2a7c1c3818702920434085807f1d423a742ee868b240100be02b815307c60b4c0788689061e06641e880a300ca075478b8f1d1e32393c0fb81fd0bba00bc7898f110c0210f4302807f03a61e1c34741d585a603c40ea8e5d1e8a05241b38f0683ab0acc3b2812d05a60274002868903aa12cc39a873b069a10f42ee8f5328fa3d421a6c2a90bf21804039834d023a07dc77e81491ca50756154885510a61f2c3419201069a07dc0fe8e531e4605240ea87871df90d3672b8f2f029245040f28f0100e60472032c2d30d1207e410184571e5e3d147a08f171e86182c2ee80650cf1028e1698689000e028c0a5814f1e3a3c6472784b303fe21540e38f1081470cfc0cc82b305a603c400280a3044e15041be837b023a24c419981f90699028e19f8199055e0b4c07880a308ae0d3408e8ae700e6185c104434d9c9a053477c40a3867e0b4c04e81f901463be477e8f071e0617740bb40a383320f8c16980f1000a047416780730dd21a9c30c80a30e490c3e057875305661d946c082af031e0b4c002819f153e110c6e78ac5020a2b9c1d28565030e080c22b808322be08c40038ab2830f0acc0cf8dcf0d960abc146800505e629fc1a5833f030e0c3c10481e507290d2e15482af13420d2a179c4c5000a203441884e30ae20bca0c3c007139e29f20a9c3e305661d9415482af05a603c400281810b3604ac275819f030e110c6e787c1020a2b9c3d587932856054c19f800700fa0274104842504f207942828395098a2e441a68c0880af0f8c15482af000a015c15a80c9068b487c354422d820a05c6213838680af0acc002817103320e1c00282af05a603c4116921707c60acc3b282a90b3604ac27581870f7e1f0407a87df0f56015c1158cb50c622c3a02bc689051e001c352805702ad08b60b8819907c60acc3b282d301e200143548673063a03d40038387045a0d1409587350e760d8c82b431d87c60acc3b282a9055e0956002822b070e0e4c58740c9800a0ad4064417185a60f8c1598765033e0aa415780f1000a05c41ed8185063a033612a800501ea26741158579011a042423780cd161d0c7615983d1000a267415982af28b602f414682d301e2001407a895100fa02741c686a9242e0c7439787351eb10c76352873b1ebd05c616983e305661d941e882a9055e0a34078800507fe03d44ce83e528b615e40b880070f4620341f48baf10e204b418e8c0c87cb0b4c078800504aa03d44ce822b0ae204241f285f301990f960028b0e87c7068c16943e1800a0f5e1b68c0c87a30abc141435d85520acc157835d15e50f3e0028659064e4d7435493090d0d0f360448c208597118432481268047008c20f42978ce20b2a02dc00500b5074e2f58816835705140d541c7806e0a5a032c065038d033614880cc827f00140e94107800a041a08bc0a5022d03fe07f813e803f001400f43c9874211aa191c2a906450ee60028724876b029454a43a58d7e13c21cfc00508150e7600282de87130aa406b4387898229fa1c0c771192d0de65f3877117d10c76084831c86df029463d436b984228fc2f08c9486cf047417a854086cb00648f64363a192084c338435f897e24bc03b416782ce05f21aecbfb050623d459d435993be092a1a8c8d509c61ddc5d0424984922e021a5cd45149d0bde0028538836f0bdc6494107836e041c54e81b6849b2a7418441b7836e0acc0a0872507e640fc0038cb10d4241420dbc725028240cc07781b6837b26440e591b7001225da0a8c67108e604740de888d1fea3fdc48081510e7609321a1c54d02ad0cde32c82270a1646a2092c1a302490c560ae816102e613fa188c0c31091033e0ae81610d5210a43a8845b013a033c21d430d82ba0584a22847b23510b860ae82e085ef1fa460442f3951e2fec630839f15e5072625281c8835f1fb40ab84370f521e8c66681ae85ab021404180248587166c09581090aea255c1b580df292e1ccc3bf42ab898a138214cc3d912150a5e2f58810838f46c4341860b038d0a1e1ab811c85033ae47f88149206909ae1798540827304e44ef41c386d21c140e1426793aa23d44ed4231814a08c414090bc80ff177c03f422d937a1a6a111c499286d071e94f812d085905de300831102ee48020d3c49b0149010e021947f0161019e033881a8313324460e93a91475060e9c88f28822f31ec3bd8c0481832c3414c8c1c811b13142ba822d0212210c60f4089800e0d1c5f34007800e1cf439b872d067e02241a58351011a0acc06083b7203e045a060c2b3015a02e40608b6313de04743388b95115a18840848ac906fa3fbc80b82910a322ce458e40c183260acc21583b114f22f3c4fd8be9232a0fd42b98d9502122ca41e287b10f6a03043de8833254e062208bc1a32916060c08b8b5a830707b432980e900e61ba4201860d0ba6029a044c0890306) (ReplayFast.packedGroup 6 0x3c6c7bc815b09024f5435484c303320c34339804d20920954275872f1a5d023616980f1000a0c9c9ae906f079d011e15780eb01ca3c6ca0c8f78805b0b4c07883e305661d940158027005a011c27e807181ea016625280a4808f02bc1598199009a0aa415780050a8603ac1c480a501863ba47bd8497061a095439d8f7c805b009c01982d30056101c1f182b30eca0aa415780f1000a067c02f93d5005a0b2c1e793e3133a472c0758005039e3be41b6814f0ade0d5c78b402d80b20b4c34491b707a23c4478e802d04c217fc429807f23620b342d1811d094a2ddc77c402787c60acc3b2802b05a6114c01980f1025601340cc805f004e05240a680470a060abc9ea82a9000a02949f191cb01d6125c78780571e15011e15793d505a603c40758f05050e3d0a013c2d301e20acc01583e30eca04ac0268027008d0136002819f01220e1a023c02b05a62014019845908a6101c1f182b30eca0aa415780f1000a066402f93d51cb60f4420b82cb00760f3c39a899d011a06d2013c3e305661d9409582d30056116407885030076105c0258047004e01c472e819907a100ee01982d30056116415982a9055e03c400280a90076066402f91f11cc60f4416593e3079e472c4ce804d02123a1a01dc2d301e200140cf803b070d02a601582b307c60b4c078800502e6108c054819f0a860e1a054c2d3005603c41f182b3000a05cc2118033080e1d9415482af0332017c8f882cb079e26740268271000e0232026c2b307c1009e2ff812b05660b4c3448027082e012c026804700e206641e88e511c9a09b403f4071800a067c221838680bf0f6c0c24057a43e42c201dd44b256500ce01d82d305660aa41ff800507c61d9414680f10066015c64a82d301e20f8c159802b08b200143928765179e1c3409682d700bd015e00280570332267405a8c0c80af00141c38057181228346494033807600141f187250056101c1598765098a05540198071133a06641c3812f06f22eba038c02b05a603c403880918a8613f2038c3e305661d9401580050076101c0aa82a9055e0b0402f86350cb2281c1e8826680bf0b4c00283e30e4a00ac22c82b301e20964167836900bd00ce159840702aa0b4c22982a9055e001405480330d5219cc03892b303d501c6002809080670b4c00282b306d211641578dcb0412101c0aa8453055203c435389bf046201c48a69309019200cc4ce40c98566001432c8dcf05820f447a540a98566101c0aa82a9055e0b4c078800501521a9c4df80c90cb201cc27e861905820f440fb8f4a819300144ce8199045a084a054c0050d5209643398091933a066412a403b8566001400383cc80730b4c344803a805f1f9c604402b815e0f8c159876505520abc16980f1000a00bc015848b038a0b2c35386550cb2156c2318039033e02a40ca83db01221c940fc820308ae186411880b312624b3c365899d000e516c00280df036d02a603380d481230acc01c802f05a600ac245865907c603c4022c005033e0f6c3928191133a028c03c4039805e00ac0e28463055e0aa491d856105a6122c32c82b31b0203c4002819900720d8c338821302220b8412d8ae705aa17941ef4039815e0aa4017802b03320b4c07882af05660f8c3b2848b0cb20714231923b0ab619543538d81000a00cc1dd821302220b8408282d5013a10c411b92cf110e1c2c1e28387084e00141c38007112206da019c2a90332035c16980f1055e0acc0028033007206a403b403985a603c4002835e80670acc169820308ae0384118402b805e0acc15482af05a603c4002803308c2024421483cf0d0e17e4307860d0c224c4c04e8989040607fc04180b10b820ce40cc8931005500ce057802f07c60acc3b28d810552063c16980f1000a08cc35386490482195432c80390b8a1d548d484ff0aca4f643638045033205ec05480d707320b541ef80cf06720cfc0158387006604ac7e38f7a808b0aa415982af008902d600287b306d9028e3b28005044221c43f483c906f100e601782330cb2195415482b3055e0b4c07880050dfe00e4022c19f28ce010c92680af0d4e0acc1698005032a0e141bd83db09b20da44988a810462115c13c4039805e08cc08c85f9000a195416980f10cb21bfc1f1818f033205ec0ba80a9008a2a0401c845728a6082419f802a808b02bc1c784d880570aa406b802f08ce0f8c1598765000a00cc1c386890256060c2138f7b1eee00ac30240398552001401782d30cb2046435383e305661d9404e81f905aa1864385872512be4bb4261919d070d00be05783e305661d9415482af031e0b4c0788005005e02dca30819902f605d401c81f9040607fc16a8091008a1f3405180c9067224c413a40a385520abc476834480cb02bc1c883ac808b02bc1c782fe80730aa4157802f016e0664994817507c60acc3b28039008a04ac0cb404583320acc0028387032e01140a480e51ed901165628e71034e3b6201cc02f055e02dc0ba819907c60acc3b282a9031e0b4c0788005007217e42fe85fb008a0e1c18e84eb1122015e1c08c0c808b00146e78ac524e6106a01cc2a9055e02dc0cc932902ea0acc3b28005007201140958a9f070e373c3658057050205340a58e8080af04b416986890bba10f442a88530d06480402b814b0292071c75381f10631015e15980050256)) (q (ReplayFast.packedGroup 6 0xf8c00281930065003e05782d3004e1acc3298753001218d402886b1031e0f8c0788005001e061400980ad078203a41db891d07ea0b5415d8361012e421a009c0af0ea618d402882d3033e373c1e18013110a081410586e905d20b5426a816680270f0c6e78753000a0da417285c907322fac221400f80060b4c07880270d6200243598653037a1d4c31a805111ce063c1f1800520d224d43e78065010a0e6457783bd076e0b9a004c0af0006009c359863500a2239c358818f000a1734004827f12fe08a400781e100e6194c0908337110a13fc1db8376801f0b4c07883e3031e009c359863500a2000c004897f00ca1ac4473822904fe0014009833d001e0ad2009c0af07c623a416980f1031e009c359863500a2000c004897f00ca1ac44738229017a00140099457040e081403e8085067e1ee40c18387000600d600283e300670294083802d894a0732009c6b111ce08a413f85cd0d6618d40288005179a08fc265894d040a12441b44009815e009c16985cd00061acc31a805111ce1ac40c783e3000a002422b8125251e004c12b820b040e119400085f109fe15940d888730d7e089c476826517350026052800300120784019402b815e2092004c0270b9a000c359863500a2063c002800910e600b40188073024200ac4988369213e039c7d44031814a000c019402d804e02940048873005a173400186b3031e00c4019c4a501e900c643980a50c6a01440028073024200ac498836905de0baa015c0af0ea60f5407483b7005500b6057802705a6000c359863500a2063c1f180f1000a1d9419688e907aa295403787610bda1c14015c6bf0d82121a004c0af004e173400188e70d660f8c0028725056a231402f83f1033d000e01380c705a600ac2e6894d0066002421289530d6618d402888e70d62063c1f180f1005a00c4032803504fe024c1148003073211644048964806b02bc01382d30d6618d4028802b0646063c0048425005a00c48d4898900661ee432c83e3061203c4002807b10e6009433481ad033e026c52a8107153a0a3c25d822105be3372015c0af0066002421282d3004e1acc1f183090c6a014447386b1031e03c40158687243e184426a8045013a000c16a846304f601941c5833d030a2a744af8d2680070b4c04e800305a900ce00482d3004e1acc32c83e30612254c35880f1000a1a2405280330c1a184433d931327c6011401a8095051e013425988530d060134212809d09323ddc7b88563247a022c100805c809b12647bd40358a060b4c212809d00fa006c4c484991f4a3ee47e18f9b1f9203b42f3873b1dee05dc04880b0806702bc0048425004e1acc063863500a2239c0c7894d016625a42698565005a00c2004c0270d620f8c019860f001200548a24009815e009c06382d30d6200cc307894d07c60e3422b86b30cb20c244a9863500a2063c0028035024a029494780090b32081c10587b928760cfc01d8a5506ae11f42b284c3070e2a7418880ef068500d601384e70d6100ce057802705a6254c23386b30c6a014447386b1031e0f8c0788689131200b40198045013a020c02682d508c6071440a8969243e046c2fc84d50aca35b44518e0f1c4600d4302404d8cb2006c10e804d0152018c10240a9813a01f4184833f01224f8c054819306b6257c54e8f78815300140cf899d00be028c13886ab2155024600280ad03320e1c4af8182809b006c169809d0106262432c8001040207d4a1d8339009a02c4056819907be0af2026c01b05a60274041833905c24f8c0268193049a257c7bc404d85a60014344899d041e028c0038fbd21c242ac3129094808b0b4c01386b30cb2254c31a805111ce0f8c0788459137e013400d8015043a0244103820b1b960b8c1b082e10089024605786b30cb2031c4a9863500a2239c358841909a61aea026c2d301e2009c359845907c61ac4473804d29361a1a026c0af00020fe4023d21f09a900ee105880905e20d845484033815e00b41698989004e031c4a986b30c6a0144358818f01e21734191894d0062159426987b9006611644df803b040e082c6e582f114aa0a2201dc27d03be10e2019c0af05a626241918027018e17344a686b30c6a01440c7802d0062159426987b90d8e46a41f1830912a603c400281c5013a44cc03e808305aa21cc40a808f033e517c1ea8a55020e0e640e88a9d09760e6c04587ed208e412429a8292806302bc1698323004e1acc32c89530d6203c4002855b08fa118c23c809d01060b549ec82c90ce2040c52a888305c21724573819f040a0f7413e8194805b02bc16980270d6619641f18309018e18d402888e70d62063c07880050e4a183401584ff0d5e0f6446281dd1ace118c23c8b1f067e029404e807d05aa04d4082811d02b206643d38c29070d00ae0028056804f00cc18582d30056116422983e305661d9415780f10d12009c0168e911d2617fc01d91b71d12177c21e88530d0646c491e80551d16399c0fb94191d1a393c1e8803103320ae4166807e80770b4c0158459004e00b474984531d22332c01982b31b020aa415780f1000a105c04680a50932125c7338e9701ae1a9c049921f030206641ed8e9527d600ec4ce8e990e6a516c29a875b192500b6057802705a600ac22983e305661d946c082a9055e03c4002802d1b1e011c04680eb01ca) (q (ReplayFast.packedGroup 6 0x1547a6403185a63d1477983e7068e053c79d8e5d03f2115c79982231ea900b601b82d30d1212cc2ee8855226a01642d2402785a61a247738f070966214c8d880551e0a115c0134015850600145988ae11812280c22e8bf7052208442ba81cf08de157a006c1e1011a0a0c0058009033e360405b8007015e000c0c682d303461d4c0a280f1000a3d1439d87351e923d2c392851b01960cbc192876102f9002e16980850006068c375800b033e211c04681e1016e03c400a800d0d5218d4323821d0062047401640318ea60d22016c00905a6068c0468003108e078405b80f1000a051c0038249005608bc4ef895b0d1a06ca015cee7004f0394726401585a6021448e400d815e0b4c00181a3001636043a9814501e2001435382590d2a11a4431400985a6068c0468003108e078405b812301e2001419f80090d6609641e88203286a01e41b587351cba0394779400980060b4c0d1808d108e078405b86350012021400686a71239003619f86b100b20d72004c635033e002419f8003031a0b4c0d18d81108e02340f080b70ea603c405d944b0032050c190802506560d5ca1d800d07320264052839b0ec2156c3168121002a1ac4252835c802b078404680130006048c16980f10ce61a9ca4d807d02ae1ea43d587a3101e005411789df16ee4d242634015800a0a6c0b581ea80270b4c078800513a62c2c14d400d8ea605141bf809704d2089a004c003031a36040f08753000a006c006801502620da412c83bd0c8e08744254003815e0b4c07880050d120f8c0c780270d661ac4473863500a2000c004801b001a00540e5803d2786119426d809d002608040fd802b27c625a490f808b0bf216e430680310ea607842b2821d01f604040f991b30eca070c166804c805700241698027000603c400681cb002a0f8c35884db013a004c0fd80050d6600f42e680570066067c0158277043e0ad414c88e9014a00b401c812d094a2ef2016c005005900ce1f182d301e2009c3598009007a173402b88e900260cfc001800d0396005435884db013a01f400d8635000a064c1ad8a55020e034c08e805e8027002400d82d3004e239c0018465007a1ac4359818f01e2004c2e680570066067c4628013007a063c01382d30d661ac447380030012006c23285cd01e2015c0198035033d00ce057863500a20f74015827d040a00042f894570aca02cc363823e8027002401388e7007a1ac49f1837500ba1d640f0801300650176057800900360b4c01388e700061194359863500a2063c35889690c220814000856501f64f8c1ba80f1001a072c00a83e309b6027403e803d000a18a402e894f1262054202fc1cd153a06ba02bc0730242047426992e2807b02bc01380030012003400a801b0d6618d402888e7031e00c43a981e1078651840f782e108ca00f2023c199015a0b4c48e80e1041d003e0e480a480130b4c01386b101e21acc47380030012011c02b800f00be0dd41ab80050c521a1c9848dce80bf015c0cc800901ad015e00780090006009c16986b30c6a0144358818f07c603c4002806300be24d4032806f06b607ec0cf83db00ae0cf2037c2d301e20f8c0c780270d6618d402880030d62003c02f893500ca239c037819f07b608a4199406f801e000c023805f004e1acc47386b1267610ac1db813280bf009c47386b100be0b740cf4063801e000c16980270d621acc031805f033e0d6c99d8bb3041a0edc0d04063815e000c023800f0012009c16986b30c6a0144358867311ce063c1f180f1000a02f41c689350f9e08542038b09262a0834194866f00e604841ad8759121a1ad43b282d3042a083419f80b7000a1a24139821b05f21cec2ed81b90966073c8ed4047815e003c0048003004e0b4c359863500a21ac40c783e301e24e2c031819f00be24d403786a3008e1592037c003004e1acc1f1815b28661f3a031c00f05a6009c35980630156093c3894063877e009c5e6800f05a6239c35886b307c603c400281ef00de018c02285af0c1a1abc0e081e880df0efc0f7810503320f8c0f088e9001e4e2c004800503c601bc19f817080df0efc0f78199001e4e2c004802705a603c403d84f300de083a03dd07d26c60704128406f85a603842364063877e0b4c19c8357008a07bc54082a50155011616982b7023d003e004800305a6009c35883e301e2001400781e1179a06f4022805d00c6066403d806f014612ea037c06303320f8c47482d3000a1c940788039025a01fc0378be680ff0ffc4fc8b27175a0a5405a407b800a0a840e0893080df0f8c47480050e4a00e40968771175d018e1f188e9000a1c940318039025a04ac131819d14cd00e601380390129018e1f188e9000a088443883a30ee208ac1c380890f2d01761f181e111d2000c16980270d6618d40788005032602b408381cd044212ec0508cdd0d961cbc181839c801f002400180270d661ac4314800900060b4c01386b10d6603c432981bd001e01168a08f250139003e00182d301e2009c35880090d66194c0de800507c61c94344800f06f6089c009876507be06640c880b7008a0da42e482cd00e61ba413585f90c1e069404591b3009b01fc14182f8808b003c004801307be06640c887590067009c1698449000602dc1f18765000a1c94344820f000e057c17c84b310ae223c3c040138006) (ReplayFast.packedGroup 6 0x2e457b83ab02dd018e0108c6900c6027c57b40638012001c084816d0f6a018c3d581a307d5018e00482c318e1017602e829f053a2b92030c0e301b500861b780210012334c02fc76b06dd00260028009095e31fa001c00306a1017600180c080b7000c14b4059815e09ba02bc00303110156001876e80a7000c0b1405180060a1201fc003007d013e0018052809b000c0894049800606aa023c00312910116001810e807b000c2aa403b8006156201cc003118100de0018596806b000c09f403380063072018c003196500be0018c90805b000c336402b8006301a013c003190500960018afe8047000c557401f80062e8200cc00315bd005e0018b0c802b000c51d40138006270a007c00301b100360018c5c8017000c60d40099962000e16981a30026002416982a9014a003452a87650b32003c0cc80030d6618d402883dd044a002c030818b0b9a01cc09180f1000a083c4ce8007005e516c051877e80270b4c00482a900060014359863500a2003400783dd044a173403980f103322954091833f0025002e001800f03160034005800905521734002888306ae04ec692927311c5003e0578009001a295400582d30552173447386b3000600140cf81a30426050442f8315110500361698003001e00340d18140801b000c00482a9001e1f440068005032624c41b48015002e0014007819306d224c4001800905521f4400f820e802f02dc1074015800a003c1b4893100120b4c154800d01e207842c3807d02a1003e006800905a60aa4358800303ba003c0cf818b027604c469283c704320c9416a8989042a081a007c00903ba0aa4359835b27162212006c00b00120b4c15486b3000603c40028199001a005c0d186710282004424e81dd2876095c07e820723ea07bc03484cf06462de2005c0090552000c16980f101ee002c08e80450332077409e400b80060b4c078800b06ae068c129400b800603dc00482a905a603c400580bb19ca29ea005c2d301e2000c91a8009055206640d1850728de00ec106400980060b4c0788005001202b40cc81a3108e05040088765001a0e1c2758d2b0f7e20c40058105246a141c07b946f23da047c213801906ae001c20382090f4a32d464a80770eba0aaa005c00300120b4c0d1800f001a06640a080f1000a00540bd8023057e0d5c18d919f243e002a011c005001202b4169800d03320e1c07880030346211c00780a50186254c3388023000e12fc11c892f24c23f0439a8fc880470b4c07880050012003433880ad03320e1c00181a3108e003c05280c312a61d9412a82df0ce6353c00540158006002416981a3108e0014056800d03320e1c27587651a561f043d5812301e2084c0f78671002a0e6c1468025004601dc20e8d2e804b0b4c03e820301c2055a011c005070e13140118007042e3022011c4c51a561ef440583e9181900560238ac71239003e0048071001b0b4c0d18199000603c40f0854309fa0f0c5bc836503dd002e057815d0332058400182d30d5210a40ad8565003203fa004c00900160f8c006809b0006067c0c5812305a603c4002899d01420f8416c810912a60054a2d853500fa03740bc400d80120f8c474800b05a603c4002899d07c2073c20380af000600341f182d3001e254c03081150032002c0cf818d1b02008c2de85c50b96487c163914512d210a404e84ff04060ac2011c0af0006002c0cf800d07c60b4c007895300c204c408a8009000a03c491a8d8109aa008c21486a900ca159431a86550706000437f830700b607643704023815e000c005819f001a0f8c169800f12a601840988009000a2674a2d811501e248d46c08123078e4c744c4809d0d0e0a2c058807d262611f4353827b0a6a01941c180010d560db418389df1ac1003e00480050016003a006c2d3001a254c00483e311d2000c005819f0316048c0788005133a516c00a80250032008c05281310b321c940518ef70efe03141b68b2c804b002c1f1800505a600244ce88e901e2101c0e783d68047001416981c508c60b54012802b009e04e200ac00305a603c45af825301ee02ec6728049050e2e0c04e400d80120f8c474800300160b4c0788005001a094c07b80bb19ca0474024835704123314198802315720332006c00907c623a400582d301e200343658015004700144ce945b01be0f5a00ac00505a603c4004800d26260f8c93986710006002c0cf818b055e075c4ce80a31dee039c79f400d8012002c00682af03b6000c0cf818b000a267400a81090496009a00ac00505a603c41b6835918110036004800b0006048c16980f1000a0034009c99d28b6525c1eb400d800e00241f188e905a603c400280cd00170b4c0d182d305661acc20181930012000c078800504ba00441ad842b27164cec3848671110a187c1be833100ea184426781190026002c55c80071e91002e001825d27160d6c16982b30d6610ac44283312676064c008870901e2001400486710806184403a837d099e0464009943b041a01f41cd861f0246325416f853500463c32004c00305a6068c00482b3076e4cec12e4009811a000c16981a3108e078405b80f10eca0024141800b0176003400a802703c202dc16980f10d1200c4259802d10a646c4019803700aa00d422980e51cb100de777814f1c9500d672d814f1e8500ce1d984571de2)))) (q (q (ReplayFast.packedGroup 5 0xbe002867120de0edc0684029867600a4909802b8042001400c8003004f03a402640178042005a009c021000600742a58019054e4e04101801300da021c902819b018a2a6a009c021000a0024001801d00320a9c9c082030026029c01b800f0e6a04a2011c0210012000c00e817f017204dc00c8a9f054e07fc10180f301d20c1401b800f001a244c2ca90ea802700140018019003e02e44be887b004200240018019003a007c0bf80b9026e2a7c10180130212001c17d401d8032000c00e80b9003e006400e80b90fde000c1ad83a9176601ac04380410051007e083802100122a84553401d800602b40108019153e04dc0098009004215d400c807d0006001c2ec82d114ca0eac1b085510382293a009c021138d00360108009003201f40098023075e003200cc1930005005e25e81bf0769000e0018005004206640294015800e0022001c0150006281a00ac0050042014c004800303321dec00a40038012007400c80170eca009c001877b01e2303418f80df0eee2dca00ec0170eca009c1cd83a707420eac1a0822716e62b9436586fd0cca303402f86f90c25006625e8002802f02fc001400d800e1762005c109003a1a42001c00d000a000c01d800a801b002400187710061000e0198009004a0d4c001801f005e15d418f82d100de1d92001c003004a334c2a0800d0d964d243da87ab106600bc004835302121a4401c83ea800700240128169000e005c0158051003215d4084816d075617643da80811066000c262803983461d9200bc009000e00940b483a1005e015c02e80170f661edc04f834f06e61f8400f83170469009e0028038804b03c402a40218012008403e80248043002401f8007004e01c4032806302d200840618181009e03bc07581a301e2067c02d80731f3a01d448d8f6504ba10ac023407580c605a4010811d05ea48d4188832c80e706040318169033e008406183ed07e634e469d80731ece03e4021407380c605a401080c3030205247ba82ad0c3d016e77683f3028d00fe013807100c605a40c080d7230650c401f81a301e2127408d819f01de03ac02d82a71e2a052477f405b800a060406b806302d2067c1ea80e3230650c403880f1023601948f891d90d86334c151806700b6056c0f3403f807e0082013c009004b001c038806500c60084252800d01e2068c0618183004e23a42ec8cd307560092038c1bf004101be0d1808080c7018c05680650029018e0318065895e0082031c033000a0024003802107964d143de880b1a8a00e400b8cd3007d00860048021144602b408b405f8012190c00640218042017c0044021800a018c0108169106a) (q (ReplayFast.packedGroup 4 0x60018a550762064c007800d001603a418180f121d2010c8f680110002122c91c812704be012c06b85612476212c1f6891c800343a400180e9001600f440e804b05b6091c20a945f00020162008c02100160bb4022802d1e3e397c0a68f46801b0bdc27c800306c20032007c0090042000c01582f50326068c040800b14aa001c01b800f1d7d0036004800b000e0dc2005c01303460024010801900462a7c001801101d20cb4056800d00160ec4512801e801b000c00c80ad00460044283801b023a0ec4006801e8037008c0dd8002801b0afc18083968017244c004802100060044074800d003201f4003876d00162712008c0130346004c0788003003a0ee41e98029076200441cb835503f20fd2008c003003a00a41d883b907a60064410801100d2141c195801b02ca124c18d884b03fe08ea014c005261200ba00ec0050032000c00e801f07a6008c01488210a0e0b141ad833503f207d424985f70ce100a600280230006006400e801f07a618548378671261207b42f680b3058e23aa011c0f1002500760d18013800a0064001801d055a080c0fc801307a600a48be833927ba1fbc05c8023006219c498481ed0cbe00d2018c0210012000c07489130a2e0c4a014c0050042004c00e81ff000605fc00c802901721c7c09b8493004e) (ReplayFast.packedGroup 3 0x47647b340138042000c05689c68023008400180ad0ec5003e0108005002a01340018001080a124c2fa835506360afc1d880ad001607b43748245001e0044274814713ae023c058401180161e3c0a3400f800a0f4c11e80611c8100060018193000100360108aa6800300840028001001a047400184fb004d003605680028003000c056800306c2003c00680f1000a00040018193001e43a48f6801b0086004c0088049003e49cc2b4401380020bf4874801b00060ec40c9800f23da295400c80128037000c0058626803307b4374865f003e07941cb4013800a43a4005800326262074106944523960e7c1f685cb0c11))) (q (ReplayFast.packedGroup 2 0x2a7c000800b002a004400c80131cfe02040d1800d01d603940e78f67080e019a00cc00507e6000a002c00307a600641ad80050042002454f80110002000c2fb80150ce2244c7fb40198856000a007c003001e10ac00a800306b60062007c0150006003c1f9801980422a7c0088001001639fc07580e51e02) (q (ReplayFast.packedGroup 1 0x68c00b40018002000c0c9801e8003009400181930012000c1e98001015a002c0078005001a0d54249943f0022001c0a340118486519a006c021001e) (ReplayFast.packedGroup 0 0x181930002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34063 : (runProg 6 (evenMask 217) (s34063,get4 s34063 0) p34063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h63 h64 h72 h76 h80 h84 h103 h108 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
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
  have good : Claims4 f s34063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7259 u116 116),(R u1 Z3 1)⟩,⟨(R u84 Z1029 84),Z5144,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5729 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6520,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3875,Z7534,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1195,(R Z5269 u103 103),Z1195,Z1195⟩,⟨Z1968,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1968,Z1968⟩,⟨(R Z2836 u103 103),Z6754,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4446,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z5496,Z1355,Z1355⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z2994,Z6906,Z2994,Z2994⟩⟩,⟨⟨Z724,(R (R Z4670 u63 63) u127 127),Z724,Z724⟩,⟨(R u93 Z1487 93),Z5622,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6246,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 (R Z3285 u63 63) 64),Z7082,(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7311,(R u65 Z31 65)⟩,⟨Z1096,(R Z5170 u103 103),Z1096,Z1096⟩,⟨Z1762,(R (R Z5751 u63 63) u127 127),Z1762,Z1762⟩,⟨(R Z2652 u20 20),(R Z6578 u116 116),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u8 Z262 8),Z4163,(R Z7637 u116 116),(R u8 Z262 8)⟩,⟨(R u84 Z1228 84),Z5298,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u40 Z2032 40),(R (R Z5862 u63 63) u127 127),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u64 (R u40 Z2857 40) 64),Z6796,(R u64 (R u40 Z2857 40) 64),(R u64 (R u40 Z2857 40) 64)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4524 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨(R u108 Z2269 108),Z6092,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3046 u127 127),Z6930,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4710,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),Z6287,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3395,(R Z7112 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7353,(R u65 Z65 65)⟩,⟨Z1131,(R (R Z5192 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1821,(R (R Z5787 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2752,Z6681,Z2752,Z2752⟩⟩,⟨⟨(R u8 Z308 8),Z4212,(R Z7718 u116 116),(R u8 Z308 8)⟩,⟨(R u93 Z1286 93),Z5436,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2051 40),Z5958,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨(R u113 Z2928 113),Z6836,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4556,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1414,(R Z5564 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6134,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3070 64),Z6982,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z920 84),Z5067,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1535 93),(R Z5682 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6410,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z7160 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R Z7495 u116 116),(R u1 Z102 1)⟩,⟨Z1154,Z5244,Z1154,Z1154⟩,⟨(R u109 Z1905 109),(R (R Z5815 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6728,Z2778,Z2778⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4350,(R Z7785 u116 116),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1333,Z5461,Z1333,Z1333⟩,⟨(R Z2158 u44 44),(R Z6006 u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2973,Z6875,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4620 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),Z5595,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2325 109),Z6188,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,Z7037,Z3202,Z3202⟩⟩,⟨⟨(R u84 Z969 84),Z5117,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1606,(R (R Z5701 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z6460,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3531,Z7212,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7263,(R u65 Z19 65)⟩,⟨(R (R u84 Z1039 84) u116 116),Z5148,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1723,Z5735,Z1723,Z1723⟩,⟨(R u49 Z2590 49),Z6526,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3879,Z7567,Z194⟩,⟨Z1199,Z5279,Z1199,Z1199⟩,⟨(R Z1972 u104 104),Z5845,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z6765,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4466 u63 63) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1359,Z5501,Z1359,Z1359⟩,⟨(R Z2213 u44 44),Z6057,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2998,Z6912,Z2998,Z2998⟩⟩,⟨⟨(R Z748 u16 16),Z4686,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5630 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6252,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7323,(R u1 Z36 1)⟩,⟨Z1111,Z5174,Z1111,Z1111⟩,⟨Z1786,(R Z5762 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2708 113),Z6586,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z282,Z4178,(R Z7646 u116 116),Z282⟩,⟨(R u84 Z1234 84),Z5304,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u40 Z2036 40),Z5866,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),Z6808,(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z518 12),Z4531,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1395,(R (R Z5531 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u108 Z2274 108),Z6113,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3050 u127 127),Z6949,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4720 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5655 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6356,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3433,Z7119,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,Z7367,(R u65 Z69 65)⟩,⟨Z1137,Z5217,Z1137,Z1137⟩,⟨Z1828,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1828,Z1828⟩,⟨Z2763,Z6704,Z2763,Z2763⟩⟩,⟨⟨Z317,Z4246,Z7725,Z317⟩,⟨(R u93 Z1299 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2095 45),Z5966,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2942,Z6843,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z567 12),Z4566,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1420,(R (R Z5576 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2306 45),Z6150,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u108 Z3094 108),Z6989,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u84 Z924 84),Z5090,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1555 29),Z5688,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z6428 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,Z7170,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R Z7506 u116 116),(R u65 Z116 65)⟩,⟨Z1169,Z5248,Z1169,Z1169⟩,⟨(R u40 Z1925 40),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2782,Z6736,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4367 u63 63) u127 127),(R Z7835 u116 116),(R u8 Z365 8)⟩,⟨Z1342,(R (R Z5472 u63 63) u127 127),Z1342,Z1342⟩,⟨(R Z2162 u44 44),Z6014,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2979,Z6885,Z2979,Z2979⟩⟩,⟨⟨Z671,(R Z4638 u103 103),Z671,Z671⟩,⟨(R Z1462 u76 76),(R Z5600 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2330 45),Z6196,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3208 u128 128),Z7043,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z979,Z5122,Z979,Z979⟩,⟨(R Z1627 u16 16),(R (R Z5707 u63 63) u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2531 49),Z6476,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,Z7227,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7285,(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R Z5157 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z5743,Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R Z6546 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4130,Z7588,(R u65 Z227 65)⟩,⟨(R u8 Z1204 8),(R Z5286 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1976 u104 104),(R (R Z5849 u63 63) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2847,Z6770,Z2847,Z2847⟩⟩,⟨⟨Z491,Z4490,Z491,Z491⟩,⟨Z1368,(R (R Z5508 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u108 Z2220 108),Z6062,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3023,Z6918,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4692 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1495 93),Z5635,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2381,(R Z6270 u116 116),Z2381,Z2381⟩,⟨Z3328,Z7092,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7337 u116 116),(R u1 Z41 1)⟩,⟨Z1117,Z5179,Z1117,Z1117⟩,⟨Z1801,Z5769,Z1801,Z1801⟩,⟨(R u113 Z2720 113),(R Z6654 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4186 u63 63) u127 127),Z7680,(R Z294 u72 72)⟩,⟨Z1242,(R (R Z5309 u63 63) u127 127),Z1242,Z1242⟩,⟨(R u40 Z2041 40),(R (R Z5870 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R (R (R Z2891 u104 104) u116 116) u128 128),Z6818,(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R (R Z2891 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z550,Z4538,Z550,Z550⟩,⟨Z1406,Z5539,Z1406,Z1406⟩,⟨(R u108 Z2282 108),Z6120,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3054,Z6961,Z3054,Z3054⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4728 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R Z5664 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),Z6368,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,Z7125,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R Z7386 u116 116),Z88⟩,⟨Z1142,Z5224,Z1142,Z1142⟩,⟨(R u40 Z1837 40),Z5803,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2770,Z6717,Z2770,Z2770⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4252 u63 63) u127 127),Z7738,(R Z347 u72 72)⟩,⟨Z1315,Z5449,Z1315,Z1315⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2959,Z6851,Z2959,Z2959⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4594,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1429 12),(R (R Z5580 u63 63) u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2315 109),Z6162,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6998,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z934,Z5096,Z934,Z934⟩,⟨(R u29 Z1567 29),Z5693,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6436,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,Z7179,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7512,(R u65 Z126 65)⟩,⟨Z1181,Z5253,Z1181,Z1181⟩,⟨(R u40 Z1937 40),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2786,(R Z6742 u116 116),Z2786,Z2786⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4402,Z7844,(R (R u8 Z374 8) u16 16)⟩,⟨Z1347,Z5479,Z1347,Z1347⟩,⟨Z2172,Z6022,Z2172,Z2172⟩,⟨Z2985,Z6891,Z2985,Z2985⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),Z5606,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6216,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3277 64),Z7055,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u84 Z1016 84),Z5129,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u80 Z1646 80),Z5714,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2555 113),Z6486,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,Z7238,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,Z7307,(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R (R Z5164 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,Z5747,Z1755,Z1755⟩,⟨(R Z2626 u116 116),Z6554,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z244,Z4146,(R Z7621 u116 116),Z244⟩,⟨(R u8 Z1215 8),(R Z5290 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u40 Z1984 40),Z5853,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u40 Z2852 40),Z6776,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4510 u63 63) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1380,Z5516,Z1380,Z1380⟩,⟨(R u108 Z2225 108),(R Z6078 u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3033,Z6922,Z3033,Z3033⟩⟩,⟨⟨(R u80 Z807 80),Z4703,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1499 93),Z5644,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2393 45),Z6280,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3341,(R Z7101 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7347 u116 116),(R u1 Z45 1)⟩,⟨Z1121,(R (R Z5186 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1815,(R (R Z5778 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2743,(R Z6666 u116 116),Z2743,Z2743⟩⟩,⟨⟨Z298,Z4198,Z7695,Z298⟩,⟨(R u29 Z1255 29),Z5426,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5886,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨(R u49 Z2908 49),Z6829,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z556,Z4548,Z556,Z556⟩,⟨Z1410,Z5554,Z1410,Z1410⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6126,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3061,Z6973,Z3061,Z3061⟩⟩,⟨⟨(R Z905 u20 20),Z5058,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1531 93),Z5674,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6402,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,Z7135,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,Z7489,(R u1 Z92 1)⟩,⟨Z1146,(R (R Z5234 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u108 Z1859 108),Z5809,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2774,Z6721,Z2774,Z2774⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4336,(R Z7757 u116 116),(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,(R Z5456 u103 103),Z1327,Z1327⟩,⟨Z2145,Z5990,Z2145,Z2145⟩,⟨Z2967,(R Z6870 u116 116),Z2967,Z2967⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4606,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1443,Z5587,Z1443,Z1443⟩,⟨(R u109 Z2321 109),Z6180,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z7024 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R Z959 u20 20),Z5112,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6452,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,Z7202,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,Z7520,(R u65 Z130 65)⟩,⟨Z1191,(R (R Z5257 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1956,(R Z5833 u103 103),Z1956,Z1956⟩,⟨Z2817,Z6748,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z5489,Z1351,Z1351⟩,⟨(R u108 Z2177 108),Z6035,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2989,Z6901,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z710 80),Z4658,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1483 29),Z5612,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z6238,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3281 64),Z7059,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u84 Z1021 84),Z5136,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5723,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z6512 u116 116),Z2575,Z2575⟩,⟨Z3570,Z7246,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7260,(R u1 Z6 1)⟩,⟨(R u84 Z1032 84),Z5145,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5730 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z6521,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3876,Z7536,(R u84 Z177 84)⟩,⟨Z1196,Z5271,Z1196,Z1196⟩,⟨Z1969,Z5839,Z1969,Z1969⟩,⟨(R (R Z2837 u103 103) u127 127),Z6755,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨Z1356,(R (R Z5498 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨Z2995,Z6907,Z2995,Z2995⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4671 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1488 93),Z5623,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6247,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 (R Z3286 u63 63) 64),Z7083,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7314 u116 116),(R u65 Z32 65)⟩,⟨Z1101,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1101,Z1101⟩,⟨Z1763,(R (R Z5752 u63 63) u127 127),Z1763,Z1763⟩,⟨(R Z2653 u20 20),(R Z6580 u116 116),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u8 Z263 8),Z4166,Z7638,(R u8 Z263 8)⟩,⟨Z1229,Z5299,Z1229,Z1229⟩,⟨(R u40 Z2033 40),Z5863,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u64 Z2858 64),Z6797,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z512,Z4526,Z512,Z512⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨(R u108 Z2270 108),Z6104,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3047 u127 127),Z6946,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4714,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5651 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),Z6288,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3397,Z7115,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R Z7356 u116 116),(R u65 Z66 65)⟩,⟨Z1133,Z5213,Z1133,Z1133⟩,⟨Z1822,(R (R Z5788 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2754,Z6683,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z309 8),(R Z4222 u103 103),(R Z7719 u116 116),(R u8 Z309 8)⟩,⟨(R u93 Z1287 93),Z5438,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6837,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4558 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1416 12),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2299 45),Z6136,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u108 Z3081 108),Z6983,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u84 Z921 84),Z5069,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1536 93),(R Z5684 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6412,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R Z7161 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,Z7501,(R u1 Z103 1)⟩,⟨Z1155,Z5245,Z1155,Z1155⟩,⟨(R u109 Z1906 109),(R (R Z5816 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z6729,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z359 8),Z4358,Z7789,(R u8 Z359 8)⟩,⟨Z1335,Z5462,Z1335,Z1335⟩,⟨(R Z2159 u44 44),(R Z6008 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2975,Z6876,Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4623 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1452,(R (R Z5597 u63 63) u127 127),Z1452,Z1452⟩,⟨(R u109 Z2326 109),Z6190,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3205 u128 128),Z7039,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z970 84),Z5118,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u64 Z1613 64),(R (R Z5704 u63 63) u127 127),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u49 Z2528 49),(R Z6470 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3533,Z7218,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z7278 u116 116),(R u65 Z20 65)⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z5149 u103 103),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1733,Z5736,Z1733,Z1733⟩,⟨(R u49 Z2591 49),Z6528,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z218,Z3881,Z7568,Z218⟩,⟨Z1200,Z5281,Z1200,Z1200⟩,⟨(R Z1973 u104 104),(R (R Z5846 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,Z6766,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4467 u63 63) u127 127),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1360,(R (R Z5502 u63 63) u127 127),Z1360,Z1360⟩,⟨(R Z2214 u44 44),Z6058,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2999,Z6913,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z755 80),Z4687,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6256,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,(R Z7089 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7326 u116 116),(R u1 Z37 1)⟩,⟨Z1112,Z5175,Z1112,Z1112⟩,⟨Z1788,(R Z5763 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2713 113),Z6588,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,Z4182,Z7658,Z290⟩,⟨Z1236,Z5305,Z1236,Z1236⟩,⟨(R u40 (R u8 Z2037 8) 40),(R (R Z5867 u63 63) u127 127),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨(R (R Z2888 u116 116) u128 128),Z6809,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z519 12),Z4532,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1396,(R Z5534 u103 103),Z1396,Z1396⟩,⟨(R u108 Z2276 108),Z6114,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z3051 u127 127),Z6950,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4722,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5660,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6358,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,(R Z7122 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7368,(R u65 Z70 65)⟩,⟨Z1138,Z5218,Z1138,Z1138⟩,⟨(R u40 Z1830 40),Z5797,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2764,Z6713,Z2764,Z2764⟩⟩,⟨⟨Z320,Z4248,Z7728,Z320⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z5968,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z6845,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z568 12),Z4584,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1423 12),Z5577,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2307 45),Z6154,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3100 u116 116) u128 128),Z6990,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z925 84),Z5091,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1556 29),Z5690,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7176,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,Z7508,(R u65 Z117 65)⟩,⟨Z1172,Z5249,Z1172,Z1172⟩,⟨(R u40 Z1928 40),(R Z5823 u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2783,Z6737,Z2783,Z2783⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4380,(R Z7837 u116 116),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1343,Z5474,Z1343,Z1343⟩,⟨(R u108 Z2164 108),Z6016,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2982,Z6887,Z2982,Z2982⟩⟩,⟨⟨(R Z692 u16 16),(R Z4640 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z5601,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6198,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,Z7044,Z3209,Z3209⟩⟩,⟨⟨Z980,Z5124,Z980,Z980⟩,⟨(R u80 Z1638 80),(R Z5709 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2532 49),Z6480,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3542,Z7229,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7287,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z5158,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,Z5744,Z1749,Z1749⟩,⟨(R u113 Z2615 113),(R Z6548 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4132,(R Z7599 u116 116),(R u65 Z232 65)⟩,⟨Z1205,(R Z5287 u103 103),Z1205,Z1205⟩,⟨(R u40 Z1978 40),Z5850,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u64 (R u40 Z2848 40) 64),(R Z6773 u116 116),(R u64 (R u40 Z2848 40) 64),(R u64 (R u40 Z2848 40) 64)⟩⟩,⟨⟨Z492,Z4494,Z492,Z492⟩,⟨Z1369,Z5509,Z1369,Z1369⟩,⟨(R u108 Z2222 108),Z6064,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3025 u63 63),Z6919,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u80 Z759 80),Z4694,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1496 93),Z5636,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z6272 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,Z7093,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7341,(R u1 Z42 1)⟩,⟨Z1118,(R (R Z5182 u63 63) u127 127),Z1118,Z1118⟩,⟨(R Z1812 u103 103),Z5772,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2726 113),(R Z6656 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4187 u63 63) u127 127),Z7688,(R Z295 u72 72)⟩,⟨(R u84 Z1245 84),(R (R Z5311 u63 63) u127 127),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 (R u8 Z2043 8) 40),(R (R Z5871 u63 63) u127 127),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),Z6819,(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z551,Z4542,Z551,Z551⟩,⟨Z1407,(R (R Z5541 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u108 Z2285 108),Z6122,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3056,(R Z6965 u116 116),Z3056,Z3056⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4730 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5666,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),Z6382,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3452,Z7126,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,Z7390,(R u1 Z89 1)⟩,⟨Z1143,Z5230,Z1143,Z1143⟩,⟨(R u108 Z1846 108),Z5804,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2771,Z6718,Z2771,Z2771⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4314,Z7739,(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,Z5451,Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z5982,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2962,Z6853,Z2962,Z2962⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4599,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1432 12),(R (R Z5583 u63 63) u127 127),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2316 109),Z6164,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6999,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,Z5099,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5694,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6440,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,(R Z7182 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3855,Z7513,(R u65 Z127 65)⟩,⟨Z1184,Z5254,Z1184,Z1184⟩,⟨(R u40 Z1940 40),(R Z5829 u103 103),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2787,Z6743,Z2787,Z2787⟩⟩,⟨⟨Z406,Z4416,Z7846,Z406⟩,⟨Z1348,(R (R Z5480 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u108 Z2174 108),Z6024,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2986,(R Z6895 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z696,(R (R (R Z4648 u63 63) u103 103) u127 127),Z696,Z696⟩,⟨(R u29 Z1474 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z6220,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3278 64),Z7056,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z5131,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u80 Z1649 80),(R (R Z5716 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2556 113),Z6488,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,Z7239,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7308,(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R Z5166 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1759,Z5748,Z1759,Z1759⟩,⟨Z2645,Z6556,Z2645,Z2645⟩⟩,⟨⟨Z247,Z4150,Z7625,Z247⟩,⟨Z1216,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1216,Z1216⟩,⟨(R u40 Z1987 40),(R (R Z5856 u63 63) u127 127),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2853,Z6777,Z2853,Z2853⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4511 u63 63) u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1381,Z5518,Z1381,Z1381⟩,⟨Z2231,(R Z6080 u116 116),Z2231,Z2231⟩,⟨Z3034,Z6923,Z3034,Z3034⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4706 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1500,Z5645,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6282,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3366,Z7105,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,Z7348,(R u65 Z62 65)⟩,⟨Z1124,(R (R Z5189 u63 63) u127 127),Z1124,Z1124⟩,⟨(R Z1817 u103 103),(R (R Z5782 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2748,(R Z6668 u116 116),Z2748,Z2748⟩⟩,⟨⟨(R Z299 u72 72),Z4202,(R Z7699 u116 116),(R Z299 u72 72)⟩,⟨(R u29 Z1267 29),Z5431,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5942,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2916,Z6830,Z2916,Z2916⟩⟩,⟨⟨Z557,(R (R Z4550 u63 63) u127 127),Z557,Z557⟩,⟨Z1411,(R (R Z5558 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6128,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨(R u64 Z3063 64),(R Z6976 u116 116),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z906 u20 20),Z5060,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),Z5675,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6404,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R Z7139 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z7490,(R u1 Z99 1)⟩,⟨Z1147,Z5235,Z1147,Z1147⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5810 u63 63) u127 127),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2775,Z6722,Z2775,Z2775⟩⟩,⟨⟨(R Z352 u103 103),(R Z4338 u103 103),Z7761,(R Z352 u103 103)⟩,⟨Z1328,Z5457,Z1328,Z1328⟩,⟨Z2154,Z5992,Z2154,Z2154⟩,⟨Z2968,(R Z6871 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4616,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1444 84),Z5589,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3169 64),(R Z7025 u116 116),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5114 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1591 93),Z5698,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6454,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z7204,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3868,Z7522,Z139⟩,⟨Z1192,(R Z5260 u103 103),Z1192,Z1192⟩,⟨Z1957,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1957,Z1957⟩,⟨Z2820,Z6750,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),Z4426,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,Z5491,Z1352,Z1352⟩,⟨(R u108 Z2178 108),Z6036,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2990,Z6903,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z711 80),Z4662,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1484 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z6240,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3282 64),(R Z7062 u116 116),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z5137 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5724 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6513,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3572,Z7248,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3594,Z7261,(R u1 Z11 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z5146,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z6522,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3877,(R Z7552 u116 116),(R u84 Z183 84)⟩,⟨Z1197,(R (R Z5276 u63 63) u127 127),Z1197,Z1197⟩,⟨Z1970,(R (R Z5842 u63 63) u127 127),Z1970,Z1970⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6758 u116 116),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z459,Z4458,Z459,Z459⟩,⟨Z1357,Z5499,Z1357,Z1357⟩,⟨(R Z2211 u44 44),Z6054,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2996,Z6908,Z2996,Z2996⟩⟩,⟨⟨(R Z746 u16 16),Z4679,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6248,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7084,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7318,(R u65 Z34 65)⟩,⟨Z1107,Z5172,Z1107,Z1107⟩,⟨Z1765,Z5756,Z1765,Z1765⟩,⟨(R Z2654 u20 20),Z6582,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z267,Z4167,Z7641,Z267⟩,⟨Z1231,Z5300,Z1231,Z1231⟩,⟨(R u40 (R u8 Z2034 8) 40),Z5864,(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨(R u40 Z2859 40),Z6801,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u12 Z513 12),Z4527,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1392,Z5529,Z1392,Z1392⟩,⟨(R u108 Z2271 108),Z6106,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3048 u127 127),Z6947,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4718 u63 63) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z6350,Z2435,Z2435⟩,⟨Z3410,Z7116,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7360,(R u65 Z67 65)⟩,⟨Z1134,(R Z5214 u103 103),Z1134,Z1134⟩,⟨(R u40 Z1824 40),(R Z5791 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2755,Z6692,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z310 8),Z4226,(R Z7721 u116 116),(R u8 Z310 8)⟩,⟨(R u93 Z1292 93),Z5439,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z5962,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),Z6839,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4560 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1417,Z5567,Z1417,Z1417⟩,⟨(R u45 Z2300 45),(R Z6146 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3082,(R Z6986 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z922 84),Z5071,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1553,(R Z5685 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6416,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,Z7165,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7502,(R u1 Z104 1)⟩,⟨Z1158,(R (R Z5246 u63 63) u127 127),Z1158,Z1158⟩,⟨(R Z1920 u103 103),(R Z5818 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,Z6731,Z2780,Z2780⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4362,Z7794,(R u40 (R u8 Z360 8) 40)⟩,⟨Z1337,(R (R Z5463 u63 63) u127 127),Z1337,Z1337⟩,⟨(R Z2160 u44 44),Z6010,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2976,Z6879,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1454 84),Z5598,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2328 109),Z6192,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u128 128),Z7041,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z971 84),Z5120,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u64 Z1619 64),Z5705,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2529 49),(R Z6472 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,(R Z7221 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7280 u116 116),(R u65 Z21 65)⟩,⟨(R (R u84 Z1041 84) u116 116),Z5150,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1735,(R (R Z5737 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6534,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3888,Z7576,(R u65 Z221 65)⟩,⟨Z1201,Z5283,Z1201,Z1201⟩,⟨(R Z1974 u104 104),Z5847,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u64 Z2845 64),Z6768,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4470,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1362,(R (R Z5505 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u108 Z2217 108),Z6059,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3009,Z6914,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z756 80),Z4688,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1493 93),Z5632,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6258,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3325,Z7090,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7330,(R u1 Z38 1)⟩,⟨Z1114,Z5176,Z1114,Z1114⟩,⟨Z1789,(R Z5764 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2714 113),Z6592,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,Z4183,(R Z7673 u116 116),Z291⟩,⟨(R u84 Z1238 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 (R u8 Z2039 8) 40),(R (R Z5868 u63 63) u127 127),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨(R (R Z2889 u104 104) u116 116),(R Z6812 u116 116),(R (R Z2889 u104 104) u116 116),(R (R Z2889 u104 104) u116 116)⟩⟩,⟨⟨(R u12 Z522 12),Z4534,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1400,Z5535,Z1400,Z1400⟩,⟨(R u108 Z2279 108),Z6115,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3052,(R Z6953 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4726 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),Z5661,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z6360,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3437,Z7123,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R Z7383 u116 116),(R u65 Z71 65)⟩,⟨Z1139,Z5220,Z1139,Z1139⟩,⟨(R u40 Z1831 40),Z5799,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2768,Z6714,Z2768,Z2768⟩⟩,⟨⟨Z340,(R (R Z4250 u63 63) u127 127),(R Z7735 u116 116),Z340⟩,⟨Z1307,Z5445,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z5974,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2953,Z6846,Z2953,Z2953⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4587 u63 63) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1425 12),Z5578,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2308 45),Z6156,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3105,Z6992,Z3105,Z3105⟩⟩,⟨⟨Z927,Z5092,Z927,Z927⟩,⟨(R u29 Z1564 29),Z5691,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6432,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,Z7177,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,Z7509,(R u65 Z118 65)⟩,⟨Z1177,(R Z5250 u103 103),Z1177,Z1177⟩,⟨Z1930,(R Z5824 u103 103),Z1930,Z1930⟩,⟨Z2784,Z6738,Z2784,Z2784⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4388,(R Z7838 u116 116),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1344,Z5476,Z1344,Z1344⟩,⟨(R u108 Z2165 108),Z6018,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2983,Z6889,Z2983,Z2983⟩⟩,⟨⟨(R Z693 u16 16),(R Z4642 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),Z5603,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3275 64),(R Z7047 u116 116),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z981,Z5125,Z981,Z981⟩,⟨(R u80 Z1640 80),Z5710,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z6482,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3560,(R Z7232 u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7288,(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z5160,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,Z5745,Z1750,Z1750⟩,⟨(R u113 Z2616 113),Z6550,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4138,Z7603,(R u65 Z233 65)⟩,⟨(R u8 Z1209 8),(R Z5288 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 Z1982 40),(R (R Z5851 u63 63) u127 127),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u40 Z2850 40),Z6774,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z502,Z4502,Z502,Z502⟩,⟨Z1370,Z5511,Z1370,Z1370⟩,⟨(R u108 Z2223 108),Z6066,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3028,Z6920,Z3028,Z3028⟩⟩,⟨⟨Z776,Z4695,Z776,Z776⟩,⟨(R u93 Z1497 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2384 45),Z6274,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3337,Z7095,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z7343,(R u1 Z43 1)⟩,⟨Z1119,Z5184,Z1119,Z1119⟩,⟨(R Z1813 u103 103),(R (R Z5773 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2734,(R Z6660 u116 116),Z2734,Z2734⟩⟩,⟨⟨(R Z296 u72 72),Z4194,(R Z7691 u116 116),(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z5312 u63 63) u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u40 Z2044 40),(R (R Z5872 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2893,Z6820,Z2893,Z2893⟩⟩,⟨⟨Z554,Z4546,Z554,Z554⟩,⟨Z1408,(R Z5543 u103 103),Z1408,Z1408⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6123,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u64 Z3057 64),Z6971,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4731 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),Z5667,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2502 49),Z6384,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3454,Z7128,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,Z7393,(R u1 Z90 1)⟩,⟨Z1144,Z5232,Z1144,Z1144⟩,⟨Z1848,(R (R Z5806 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2772,Z6719,Z2772,Z2772⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4316,(R Z7754 u116 116),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,(R (R Z5453 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2133,Z5984,Z2133,Z2133⟩,⟨Z2965,Z6854,Z2965,Z2965⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4602,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1440,(R (R Z5585 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6170,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7003 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5101 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),Z5695,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6444,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,Z7185,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R Z7516 u116 116),(R u65 Z128 65)⟩,⟨Z1187,Z5255,Z1187,Z1187⟩,⟨Z1943,(R Z5830 u103 103),Z1943,Z1943⟩,⟨Z2797,Z6745,Z2797,Z2797⟩⟩,⟨⟨Z429,(R (R Z4418 u63 63) u127 127),Z429,Z429⟩,⟨Z1349,(R Z5483 u103 103),Z1349,Z1349⟩,⟨(R u108 Z2175 108),Z6030,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2987,Z6898,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z708 80),Z4650,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),(R Z5609 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),Z6224,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3279 64),Z7057,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z5132,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1654 u128 128),Z5718,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),Z6496,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R Z7242 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,Z7309,(R u65 Z29 65)⟩,⟨Z1091,(R Z5168 u103 103),Z1091,Z1091⟩,⟨Z1760,(R (R Z5749 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2650 u20 20),Z6560,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z251 8),Z4156,Z7633,(R u8 Z251 8)⟩,⟨(R u8 Z1217 8),Z5296,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1989,(R (R Z5859 u63 63) u127 127),Z1989,Z1989⟩,⟨(R u64 (R u40 Z2854 40) 64),Z6793,(R u64 (R u40 Z2854 40) 64),(R u64 (R u40 Z2854 40) 64)⟩⟩,⟨⟨(R Z508 u76 76),Z4516,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1383,(R (R Z5520 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2235,Z6082,Z2235,Z2235⟩,⟨Z3035,(R Z6926 u116 116),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4707 u63 63) u127 127),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1501 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),Z6284,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3392,Z7107,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,Z7350,(R u65 Z63 65)⟩,⟨Z1125,Z5190,Z1125,Z1125⟩,⟨Z1818,Z5783,Z1818,Z1818⟩,⟨Z2749,Z6674,Z2749,Z2749⟩⟩,⟨⟨Z300,Z4206,Z7701,Z300⟩,⟨Z1278,Z5433,Z1278,Z1278⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5954,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨(R u113 Z2921 113),(R Z6833 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4551 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1412,(R Z5561 u103 103),Z1412,Z1412⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6130,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u64 Z3065 64),Z6979,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z907 u20 20),Z5061,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1533 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6406,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z7143,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7491,(R u1 Z100 1)⟩,⟨Z1148,(R Z5239 u103 103),Z1148,Z1148⟩,⟨Z1871,(R (R Z5813 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2776,(R Z6725 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z354 8),(R Z4340 u103 103),(R Z7782 u116 116),(R u8 Z354 8)⟩,⟨Z1329,Z5459,Z1329,Z1329⟩,⟨Z2156,Z5994,Z2156,Z2156⟩,⟨Z2970,(R Z6872 u116 116),Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4618 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1446,(R Z5590 u103 103),Z1446,Z1446⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3170 64),Z7029,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u84 Z967 84),Z5115,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1593 93),Z5699,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6456,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3527,Z7206,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3873,(R Z7525 u116 116),Z141⟩,⟨Z1193,Z5265,Z1193,Z1193⟩,⟨Z1960,(R Z5835 u103 103),Z1960,Z1960⟩,⟨(R (R Z2834 u103 103) u127 127),Z6751,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4430,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R (R Z5493 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2182,Z6046,Z2182,Z2182⟩,⟨Z2991,Z6904,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z712 80),Z4666,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1485 93),Z5618,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6242,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3283 64),Z7065,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u84 Z1026 84),Z5139,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6514,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,(R Z7251 u116 116),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7262,(R u1 Z18 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R (R Z5147 u63 63) u127 127),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z6524,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3878,Z7559,(R (R Z189 u72 72) u76 76)⟩,⟨Z1198,(R Z5277 u103 103),Z1198,Z1198⟩,⟨(R Z1971 u104 104),Z5844,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6762,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z471 12),Z4462,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1358,Z5500,Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6056,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2997,(R Z6911 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R Z747 u16 16),Z4683,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5627 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6250,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7085,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7320,Z35⟩,⟨Z1108,Z5173,Z1108,Z1108⟩,⟨Z1770,(R (R Z5760 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z4171,Z7643,Z281⟩,⟨(R u84 Z1232 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u40 Z2035 40),(R (R Z5865 u63 63) u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2870,Z6807,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z517 12),Z4530,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1393,Z5530,Z1393,Z1393⟩,⟨(R u108 Z2273 108),Z6108,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3049,Z6948,Z3049,Z3049⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4719 u63 63) u127 127),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5654,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6354,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3432,Z7118,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R Z7364 u116 116),(R u65 Z68 65)⟩,⟨Z1135,Z5216,Z1135,Z1135⟩,⟨(R u40 Z1825 40),(R Z5792 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2762,Z6696,Z2762,Z2762⟩⟩,⟨⟨Z314,Z4242,Z7724,Z314⟩,⟨(R u93 Z1293 93),Z5441,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),Z5964,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2939 113),(R Z6842 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z564,Z4562,Z564,Z564⟩,⟨(R u12 Z1419 12),Z5569,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2302 45),(R Z6148 u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u108 Z3088 108),Z6987,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5072 u63 63) u127 127),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1554 29),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z6426 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,Z7168,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,Z7503,(R u65 Z115 65)⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨Z1924,(R Z5819 u103 103),Z1924,Z1924⟩,⟨Z2781,Z6732,Z2781,Z2781⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R (R Z4366 u63 63) u127 127),(R Z7833 u116 116),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2161,Z6012,Z2161,Z2161⟩,⟨Z2978,Z6884,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4636 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1457 84),Z5599,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2329,Z6194,Z2329,Z2329⟩,⟨(R Z3207 u128 128),Z7042,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z972 84),Z5121,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1624 64),(R (R Z5706 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2530 49),Z6474,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3538,Z7224,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7281 u116 116),(R u65 Z22 65)⟩,⟨Z1042,(R (R Z5156 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1736,(R (R Z5742 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3889,Z7586,(R u65 Z226 65)⟩,⟨Z1203,(R (R Z5284 u63 63) u127 127),Z1203,Z1203⟩,⟨Z1975,Z5848,Z1975,Z1975⟩,⟨(R u40 Z2846 40),Z6769,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z478,(R Z4482 u103 103),Z478,Z478⟩,⟨Z1364,(R (R Z5507 u63 63) u127 127),Z1364,Z1364⟩,⟨(R u108 Z2219 108),Z6060,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3021 u63 63),Z6915,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4691 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1494 93),Z5633,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6260,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3326,Z7091,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7332,(R u1 Z39 1)⟩,⟨Z1116,(R (R Z5177 u63 63) u127 127),Z1116,Z1116⟩,⟨Z1791,(R (R (R Z5767 u63 63) u103 103) u127 127),Z1791,Z1791⟩,⟨(R u113 Z2719 113),Z6596,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,Z4184,(R Z7676 u116 116),Z293⟩,⟨(R u84 Z1240 84),Z5308,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 (R u8 Z2040 8) 40),Z5869,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6813,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨Z531,Z4535,Z531,Z531⟩,⟨Z1402,Z5537,Z1402,Z1402⟩,⟨(R u108 Z2280 108),Z6118,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u64 Z3053 64),Z6960,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4727 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2495 49),Z6362,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3439,Z7124,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z87,Z3767,(R Z7385 u116 116),Z87⟩,⟨Z1140,(R (R Z5221 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1834,(R (R Z5801 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2769,Z6715,Z2769,Z2769⟩⟩,⟨⟨Z343,(R (R Z4251 u63 63) u127 127),Z7736,Z343⟩,⟨Z1309,(R Z5446 u103 103),Z1309,Z1309⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2958,(R Z6850 u116 116),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4588 u63 63) u127 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1426,Z5579,Z1426,Z1426⟩,⟨(R u45 Z2312 45),Z6160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6995 u116 116),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z929,Z5093,Z929,Z929⟩,⟨(R u29 Z1565 29),(R (R Z5692 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),Z6434,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7178,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,Z7510,(R u65 Z125 65)⟩,⟨Z1180,Z5251,Z1180,Z1180⟩,⟨(R u40 Z1936 40),(R Z5825 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2785,Z6739,Z2785,Z2785⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z4390 u103 103),(R Z7840 u116 116),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1346,Z5478,Z1346,Z1346⟩,⟨(R u108 Z2166 108),Z6020,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2984,Z6890,Z2984,Z2984⟩⟩,⟨⟨(R Z694 u16 16),(R Z4644 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),Z5605,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R Z6212 u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3276 64),Z7054,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z988,(R (R Z5126 u63 63) u127 127),Z988,Z988⟩,⟨(R u80 Z1644 80),Z5712,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2554 113),Z6484,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3561,Z7235,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7290,(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z5162,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1751,(R (R Z5746 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u113 Z2617 113),Z6552,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R Z7618 u116 116),(R u65 Z239 65)⟩,⟨(R u8 Z1211 8),(R Z5289 u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 Z1983 40),(R (R Z5852 u63 63) u127 127),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u64 Z2851 64),Z6775,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z504,Z4506,Z504,Z504⟩,⟨Z1374,Z5512,Z1374,Z1374⟩,⟨(R u108 Z2224 108),Z6068,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3029,Z6921,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z806 80),Z4698,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1498 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6276,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,Z7096,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7344,(R u1 Z44 1)⟩,⟨Z1120,Z5185,Z1120,Z1120⟩,⟨(R Z1814 u103 103),Z5777,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2742,(R Z6664 u116 116),Z2742,Z2742⟩⟩,⟨⟨(R Z297 u72 72),Z4196,Z7692,(R Z297 u72 72)⟩,⟨Z1254,Z5424,Z1254,Z1254⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5874,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨(R u49 Z2895 49),Z6826,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,Z4547,Z555,Z555⟩,⟨Z1409,(R (R Z5550 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6124,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u64 Z3059 64),Z6972,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z883,(R (R Z4732 u63 63) u127 127),Z883,Z883⟩,⟨(R u93 Z1530 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6392,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R Z7131 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,Z7395,(R u1 Z91 1)⟩,⟨Z1145,Z5233,Z1145,Z1145⟩,⟨(R u108 Z1853 108),Z5808,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2773,Z6720,Z2773,Z2773⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4334,(R Z7756 u116 116),(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,Z5455,Z1323,Z1323⟩,⟨Z2136,Z5988,Z2136,Z2136⟩,⟨Z2966,(R Z6869 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4603,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u84 Z1441 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z6172,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7022 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),Z5110,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),Z5696,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6450,Z2522,Z2522⟩,⟨Z3503,Z7186,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,Z7517,(R u65 Z129 65)⟩,⟨Z1190,Z5256,Z1190,Z1190⟩,⟨Z1949,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1949,Z1949⟩,⟨Z2803,Z6746,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4419 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1350,Z1350⟩,⟨(R u108 Z2176 108),Z6034,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2988,Z6899,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z709 80),Z4651,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1477 29),Z5610,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6228,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3280 64),Z7058,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u84 Z1020 84),Z5135,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5722,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6500,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3569,Z7245,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,Z7310,(R u65 Z30 65)⟩,⟨Z1095,(R Z5169 u103 103),Z1095,Z1095⟩,⟨Z1761,Z5750,Z1761,Z1761⟩,⟨(R Z2651 u20 20),Z6564,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z261 8),Z4162,Z7634,(R u8 Z261 8)⟩,⟨(R u8 Z1221 8),(R (R Z5297 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1996,(R (R Z5861 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u40 Z2856 40),Z6795,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R Z509 u76 76),Z4520,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨Z2241,Z6084,Z2241,Z2241⟩,⟨Z3045,Z6927,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4708 u63 63) u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5648,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6286,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3393,Z7108,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,Z7351,(R u65 Z64 65)⟩,⟨Z1128,(R (R Z5191 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u40 Z1819 40),(R (R Z5785 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2750,Z6680,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z303 8),Z4210,Z7703,(R u8 Z303 8)⟩,⟨(R u93 Z1281 93),Z5434,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5956,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨(R u113 Z2927 113),Z6835,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4552 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1413,(R Z5563 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6132,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3067,Z6980,Z3067,Z3067⟩⟩,⟨⟨Z908,Z5064,Z908,Z908⟩,⟨(R u93 Z1534 93),(R Z5681 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6408,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R Z7159 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,Z7492,(R u1 Z101 1)⟩,⟨Z1149,Z5240,Z1149,Z1149⟩,⟨(R u45 Z1873 45),Z5814,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2777,Z6726,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z356 8),Z4342,(R Z7784 u116 116),(R u8 Z356 8)⟩,⟨Z1330,Z5460,Z1330,Z1330⟩,⟨(R Z2157 u44 44),Z5996,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2972,Z6874,Z2972,Z2972⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4619 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1448 84),Z5592,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2324 109),Z6186,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,Z7034,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z968 84),Z5116,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1604 u127 127),Z5700,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2526 49),Z6458,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R Z7209 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3874,(R Z7533 u116 116),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1194,(R (R Z5267 u63 63) u127 127),Z1194,Z1194⟩,⟨Z1967,(R (R (R Z5836 u63 63) u103 103) u127 127),Z1967,Z1967⟩,⟨(R Z2835 u127 127),Z6753,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5495,Z1354,Z1354⟩,⟨Z2187,Z6048,Z2187,Z2187⟩,⟨Z2993,Z6905,Z2993,Z2993⟩⟩,⟨⟨Z722,Z4667,Z722,Z722⟩,⟨(R u93 Z1486 93),Z5621,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z6244,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3284 64),Z7066,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u84 Z1027 84),Z5141,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5728 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6516,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,Z7254,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34063 ok34063)
