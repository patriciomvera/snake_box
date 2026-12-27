import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s11797 : Store4 := (node (node (node (node (node (lf 1106053) (lf 5839167571) (lf 3408255) (lf 963865984212058158)) (node (lf 1237015) (lf 1925351) (lf 13087014976) (lf 116554675683404)) (node (lf 31339638579221) (lf 139104933028083) (lf 1144014369366392860) (lf 31339638579221)) (node (lf 614467) (lf 8523620417) (lf 17046683744) (lf 614467))) (node (node (lf 2617434119) (lf 1108007568553951430) (lf 11678277678) (lf 136351522078772)) (node (lf 85837127663780156267462668) (lf 15638257863) (lf 13087014990) (lf 1144052852273938510)) (node (lf 9076653869361651925142) (lf 2023543) (lf 139646433067036) (lf 9076653869361651925142)) (node (lf 118210990497927) (lf 3162407) (lf 94563100786732) (lf 118210990497927))) (node (node (lf 3020136461) (lf 1827019) (lf 94568939520044) (lf 5235114048)) (node (lf 3154485291) (lf 59930162339885) (lf 138555109113923) (lf 7674485120582419595272)) (node (lf 1548459) (lf 9372063017957968363734) (lf 11543511084) (lf 1548459)) (node (lf 7047094345) (lf 3522881) (lf 1117010366875484204) (lf 7047094345))) (node (node (lf 3288457225) (lf 8523620447) (lf 107214464090164) (lf 136353803845696)) (node (lf 7010555477762724118670) (lf 16040960209) (lf 94564442800156) (lf 7674638245168773726220)) (node (lf 16980091061) (lf 2056427) (lf 2031680) (lf 16980091061)) (node (lf 100344827939109294114897932) (lf 3391835) (lf 9371765740242601426990) (lf 100344827939109294114897932)))) (node (node (node (lf 1204359) (lf 16309215443) (lf 1335324) (lf 1144009971320225838)) (node (lf 1761431) (lf 1990851) (lf 138551552344128) (lf 16643784780)) (node (lf 6936804533563976614036) (lf 139104664576181) (lf 116553870213148) (lf 6936804533563976614036)) (node (lf 1663171) (lf 3547567) (lf 783720897457799212) (lf 1663171))) (node (node (lf 11208351879) (lf 1108007568553853078) (lf 1335372) (lf 1144050656874577972)) (node (lf 1368227) (lf 15503777959) (lf 116554675683395) (lf 1144050659156279382)) (node (lf 35737953558581) (lf 136905775538359) (lf 116554675683356) (lf 35737953558581)) (node (lf 1646665) (lf 3522863) (lf 136350985093164) (lf 1646665))) (node (node (lf 9463480452) (lf 6510321749) (lf 819750794189783086) (lf 139646433067072)) (node (lf 15772016811) (lf 16980484269) (lf 11543085084) (lf 7674737322161552801800)) (node (lf 1126004373065187498) (lf 136905775554793) (lf 139649654702126) (lf 1126004373065187498)) (node (lf 8560226109437932765320) (lf 3457357) (lf 1144050656337707052) (lf 8560226109437932765320))) (node (node (lf 5435924489) (lf 17114587351) (lf 1144014369366499382) (lf 139654620758080)) (node (lf 4362477615) (lf 16040730801) (lf 95662746484764) (lf 7674638246268285353998)) (node (lf 8523358271) (lf 1139548161054703804) (lf 786508) (lf 8523358271)) (node (lf 100949364644900102929432590) (lf 3318163) (lf 954858784151830574) (lf 100949364644900102929432590)))) (node (node (node (lf 1597579) (lf 990909030104334484) (lf 117653516083228) (lf 98961281515572)) (node (lf 1237129) (lf 15638241477) (lf 954873085252239432) (lf 136353669611598)) (node (lf 9002857885867424645268) (lf 136905641205973) (lf 138546787123228) (lf 9002857885867424645268)) (node (lf 97926681115941660810297348) (lf 3408145) (lf 1116988376642601004) (lf 97926681115941660810297348))) (node (node (lf 1122313) (lf 761931) (lf 16912769148) (lf 1144014369366573110)) (node (lf 99517413499013) (lf 16712016101) (lf 117654187327555) (lf 1144052860461236348)) (node (lf 16711622837) (lf 136905775440087) (lf 1144031961552699420) (lf 16711622837)) (node (lf 5436416071) (lf 3473723) (lf 94563235102764) (lf 5436416071))) (node (node (lf 1171471) (lf 8389369941) (lf 107214061436974) (lf 138546787237952)) (node (lf 90673421238059478307651596) (lf 69826438094895) (lf 16912449564) (lf 7674485122781442850828)) (node (lf 8389140541) (lf 136905708437688) (lf 12214599734) (lf 8389140541)) (node (lf 5302231115) (lf 3457359) (lf 1116991675311751214) (lf 5302231115))) (node (node (lf 1225023082331226124) (lf 794705) (lf 5235040320) (lf 109957605867592)) (node (lf 3691421747) (lf 130857723101360) (lf 1144009971319816220) (lf 3691421747)) (node (lf 1564855) (lf 2089087) (lf 17046683726) (lf 1564855)) (node (lf 53331750412365) (lf 3228009) (lf 1144009971319963694) (lf 53331750412365)))) (node (node (node (lf 11074117765) (lf 7986667591) (lf 16643547164) (lf 98962489573428)) (node (lf 101165137297544) (lf 16443547813) (lf 6443073603) (lf 1144031961552699470)) (node (lf 101717107957911) (lf 139104664461493) (lf 116553870311452) (lf 101717107957911)) (node (lf 1026930679425286276) (lf 3440925) (lf 9371756731943835041836) (lf 1026930679425286276))) (node (node (lf 109960357789828) (lf 1810643) (lf 17047249022) (lf 1135043457754038326)) (node (lf 10847144912192639614982) (lf 16040943787) (lf 16643784771) (lf 5239505895649074839560)) (node (lf 1007659) (lf 140204310421687) (lf 139654620758044) (lf 1007659)) (node (lf 5436416069) (lf 3408193) (lf 1144008871808434220) (lf 5436416069))) (node (node (lf 95667109314694) (lf 8389369885) (lf 107214463828020) (lf 136353669611584)) (node (lf 8707709974640019669132) (lf 16040911023) (lf 94562295316508) (lf 6494001588452941152268)) (node (lf 4094009373) (lf 1040507) (lf 639040) (lf 4094009373)) (node (lf 100344237589254090412032012) (lf 3424597) (lf 7822239238048180518958) (lf 100344237589254090412032012))) (node (node (lf 1220629) (lf 1892581) (lf 116561319460928) (lf 1144024264971386952)) (node (lf 16308953267) (lf 16577880243) (lf 98962489376796) (lf 16308953267)) (node (lf 2089151) (lf 1148555360443547838) (lf 138552827412566) (lf 2089151)) (node (lf 5436448841) (lf 3187075) (lf 136351119409198) (lf 5436448841))))) (node (node (node (node (lf 1138821) (lf 7718232147) (lf 3473791) (lf 1117010367009701934)) (node (lf 1237139) (lf 1990887) (lf 16643547200) (lf 1144030862041055308)) (node (lf 31339638464533) (lf 136905641320661) (lf 109955995140124) (lf 31339638464533)) (node (lf 680003) (lf 8389402689) (lf 16913465468) (lf 680003))) (node (node (lf 9597689991) (lf 999917328870719638) (lf 12080930868) (lf 1144013269854961716)) (node (lf 122058542596238) (lf 16577847527) (lf 16643637315) (lf 1144030862041153620)) (node (lf 9076626847213796245654) (lf 69826975031351) (lf 117653516173340) (lf 9076626847213796245654)) (node (lf 1035945575462789314) (lf 3457325) (lf 94563235004460) (lf 1035945575462789314))) (node (node (lf 5167620109) (lf 1728715) (lf 94564442988588) (lf 116553870311488)) (node (lf 11745468587) (lf 68726792233005) (lf 139654620758083) (lf 7674638242969750470664)) (node (lf 1564851) (lf 9372063017957968363702) (lf 11677466670) (lf 1564851)) (node (lf 5436416009) (lf 3547567) (lf 9371909854331165917228) (lf 5436416009))) (node (node (lf 5435940873) (lf 6376054863) (lf 954863182198366262) (lf 1144031961552699456)) (node (lf 1450033) (lf 16040960177) (lf 136350984929308) (lf 8560081960708442816524)) (node (lf 16980091053) (lf 2072701) (lf 16912449600) (lf 16980091053)) (node (lf 100949364644900102929465414) (lf 3440987) (lf 900815587818078254) (lf 100949364644900102929465414)))) (node (node (node (lf 1335431) (lf 5704933445) (lf 4496818204) (lf 1135043457217167406)) (node (lf 14429905047) (lf 8929278100447367282850) (lf 139646432993344) (lf 139646433230924)) (node (lf 9002857885867424759972) (lf 139104933028069) (lf 117653516058652) (lf 9002857885867424759972)) (node (lf 1728707) (lf 3383707) (lf 783720898397323308) (lf 1728707))) (node (node (lf 13355835527) (lf 6510272597) (lf 14362001475) (lf 100060793143350)) (node (lf 1400995) (lf 197919140266084) (lf 136353669611587) (lf 138555109113952)) (node (lf 12416639157) (lf 140204444672231) (lf 136353669611548) (lf 12416639157)) (node (lf 4899528773) (lf 3424565) (lf 1135001672419377196) (lf 4899528773))) (node (node (lf 94567463469188) (lf 6510321741) (lf 107214061174830) (lf 116553870327872)) (node (lf 15771984011) (lf 139104127590573) (lf 524316) (lf 8560181037701221892104)) (node (lf 4362575925) (lf 136905641238713) (lf 12080119860) (lf 4362575925)) (node (lf 1044945627757707400) (lf 3539277) (lf 9372080991117006307372) (lf 1044945627757707400))) (node (node (lf 5436219405) (lf 1827031) (lf 109964249595968) (lf 109957605851208)) (node (lf 4362477613) (lf 15906513073) (lf 963865983540641820) (lf 7674737355146901635140)) (node (lf 8523341879) (lf 1139548161054572732) (lf 16912449612) (lf 8523341879)) (node (lf 100949364644899552838074382) (lf 3514795) (lf 963865983540789294) (lf 100949364644899552838074382)))) (node (node (node (lf 7158066364012550996100) (lf 1098999269653364884) (lf 10939531292) (lf 963869282075672628)) (node (lf 1220745) (lf 15906676933) (lf 963880277192015939) (lf 1144030862041055310)) (node (lf 31339772796967) (lf 136905641205941) (lf 139646432968732) (lf 31339772796967)) (node (lf 125908377215173) (lf 3457297) (lf 9371729710346070769708) (lf 125908377215173))) (node (node (lf 1188989884648439812) (lf 680011) (lf 16912449603) (lf 954863182198456374)) (node (lf 125906229502117) (lf 16712016073) (lf 136353803845699) (lf 792710508485935116)) (node (lf 516139) (lf 136905775440055) (lf 16643784732) (lf 516139)) (node (lf 7047028807) (lf 3506491) (lf 963864884029259820) (lf 7047028807))) (node (node (lf 3154239495) (lf 6241820701) (lf 136351119335470) (lf 139646433083456)) (node (lf 8707709976289488486564) (lf 17114718443) (lf 17046683676) (lf 6493920523659648335884)) (node (lf 4094074925) (lf 136905708339384) (lf 139650191573046) (lf 4094074925)) (node (lf 15772246155) (lf 3490127) (lf 9371756733043346669614) (lf 15772246155))) (node (node (lf 1225023082331209736) (lf 827459) (lf 13086867520) (lf 954873078608461896)) (node (lf 12282405043) (lf 129757943038128) (lf 98960341893148) (lf 12282405043)) (node (lf 17114325175) (lf 115457101795695841518534718) (lf 14227865684) (lf 17114325175)) (node (lf 5436465229) (lf 3482023) (lf 900815589428756526) (lf 5436465229)))) (node (node (node (lf 11074183301) (lf 5839052823) (lf 138546787147804) (lf 136351522062388)) (node (lf 237595) (lf 15369543845) (lf 139646433067075) (lf 139646433230926)) (node (lf 105015777091735) (lf 139104664330421) (lf 117653516156956) (lf 105015777091735)) (node (lf 1026937276495052932) (lf 3473693) (lf 819749694476828716) (lf 1026937276495052932))) (node (node (lf 9597722763) (lf 1810635) (lf 94562496806956) (lf 954873077803057216)) (node (lf 127005875364007) (lf 9224444023324234301610) (lf 138546787385411) (lf 6493884492663606050824)) (node (lf 94905178124558540946620442) (lf 140204310323415) (lf 1144052852273938460) (lf 94905178124558540946620442)) (node (lf 57729796874309) (lf 3440961) (lf 94564443078700) (lf 57729796874309))) (node (node (lf 1006739465) (lf 16980353237) (lf 954862082686738484) (lf 1135023662652096576)) (node (lf 8707709976289488437388) (lf 17114718383) (lf 94563100622876) (lf 6789194529629104635916)) (node (lf 8389107757) (lf 2072827) (lf 14227767360) (lf 8389107757)) (node (lf 100344827885064449117683724) (lf 3359063) (lf 7896026214343152943150) (lf 100344827885064449117683724))) (node (node (lf 46732801187861) (lf 1925349) (lf 117653516083264) (lf 117653516173388)) (node (lf 8929043885775664726162) (lf 9224480056519836713138) (lf 136351521865756) (lf 8929043885775664726162)) (node (lf 11806208975238779568176) (lf 1148555359906676926) (lf 139652339056726) (lf 11806208975238779568176)) (node (lf 6510223437) (lf 3416479) (lf 95663954706478) (lf 6510223437))))) (node (node (node (node (lf 1335429) (lf 14430150867) (lf 3244417) (lf 9371909855430677545006)) (node (lf 1237127) (lf 1892547) (lf 16644595776) (lf 136353803845708)) (node (lf 93091568025198314593337364) (lf 136905641320629) (lf 5100797980) (lf 93091568025198314593337364)) (node (lf 1614019) (lf 211114689265728) (lf 17047683198) (lf 1614019))) (node (node (lf 10134560903) (lf 1108007568553951382) (lf 12215148598) (lf 9371900851529957670964)) (node (lf 319523) (lf 16040911047) (lf 963886874261880899) (lf 1144050659022061652)) (node (lf 9076653869361651826838) (lf 140204444672243) (lf 6443089948) (lf 9076653869361651826838)) (node (lf 1035937878814244998) (lf 3359023) (lf 954857684640202796) (lf 1035937878814244998))) (node (node (lf 5167751181) (lf 1126021967398977738) (lf 107213927219244) (lf 117653516156992)) (node (lf 11611234443) (lf 16980484331) (lf 139654621323390) (lf 7305793433487435923464)) (node (lf 1564843) (lf 9150697582724241866934) (lf 11677728814) (lf 1564843)) (node (lf 7047028745) (lf 3293509) (lf 136350985355308) (lf 7047028745))) (node (node (lf 5436219407) (lf 8523604055) (lf 100062001127478) (lf 16643784768)) (node (lf 35737416622125) (lf 16040927441) (lf 1144008871808172060) (lf 8707655913298387664908)) (node (lf 4362592311) (lf 114852565098911132447113276) (lf 17046683712) (lf 4362592311)) (node (lf 100948774286038799349235726) (lf 3473755) (lf 95662612414510) (lf 100948774286038799349235726)))) (node (node (node (lf 1597575) (lf 102762974726246480931749908) (lf 13086752796) (lf 1144050656471924782)) (node (lf 14429905047) (lf 7315726437) (lf 139651063988288) (lf 138555109113932)) (node (lf 9002857885867424759956) (lf 139104933028053) (lf 6442975260) (lf 9002857885867424759956)) (node (lf 1613893) (lf 3326217) (lf 7895990184446622285868) (lf 1613893))) (node (node (lf 13355901063) (lf 6510272585) (lf 1335392) (lf 100062001102902)) (node (lf 1466531) (lf 1621353597059760200) (lf 1135023662652096579) (lf 139654620758112)) (node (lf 136901614297269) (lf 140204444672215) (lf 1144030862041055260) (lf 136901614297269)) (node (lf 57729259987013) (lf 3424567) (lf 1144008871808335916) (lf 57729259987013))) (node (node (lf 11543879818) (lf 6510321693) (lf 954858784151855150) (lf 117653516173376)) (node (lf 8633859947400709554314) (lf 1957999) (lf 13422362652) (lf 8560226073697495678984)) (node (lf 4362575917) (lf 136905708437736) (lf 12080382004) (lf 4362575917)) (node (lf 1044949476249747592) (lf 3359055) (lf 810743594733699118) (lf 1044949476249747592))) (node (node (lf 5436219401) (lf 2089183) (lf 5100822592) (lf 136352864239688)) (node (lf 11879702701) (lf 130857723298000) (lf 95663954444316) (lf 8560226106682844512324)) (node (lf 8523341871) (lf 1139548160517701820) (lf 786510) (lf 8523341871)) (node (lf 1712209) (lf 3309923) (lf 136351119310894) (lf 1712209)))) (node (node (node (lf 4630585349) (lf 1761367) (lf 6442999836) (lf 98962489475124)) (node (lf 1515669) (lf 15906676901) (lf 963880284506996808) (lf 117654187327566)) (node (lf 31339772698647) (lf 136905641074869) (lf 109956263641116) (lf 31339772698647)) (node (lf 1026937276696404162) (lf 3375389) (lf 810742495222071340) (lf 1026937276696404162))) (node (node (lf 13490004103) (lf 104576584825608356753915930) (lf 17046986878) (lf 100062001217590)) (node (lf 1026915284114751620) (lf 16040960235) (lf 1135024762163740739) (lf 936857582399258694)) (node (lf 1007679) (lf 136905775308983) (lf 139646433230876) (lf 1007679)) (node (lf 4899528713) (lf 3350935) (lf 94564443062316) (lf 4899528713))) (node (node (lf 5301985295) (lf 8389369933) (lf 1144009971319988270) (lf 963886874261880896)) (node (lf 8707655931444491223180) (lf 16040943791) (lf 783720896249823260) (lf 6493929530858903093260)) (node (lf 4094074909) (lf 136905574121656) (lf 13422362688) (lf 4094074909)) (node (lf 128656485138570) (lf 3539279) (lf 819750793988456494) (lf 128656485138570))) (node (node (lf 12013723795) (lf 843843) (lf 116553870213155) (lf 9371900862525073948744)) (node (lf 16308936883) (lf 16577896691) (lf 954862082686615580) (lf 16308936883)) (node (lf 1564847) (lf 1148555360443678942) (lf 139652204838996) (lf 1564847)) (node (lf 5436465225) (lf 3252619) (lf 9371846805035894243374) (lf 5436465225)))) (node (node (node (lf 13221666949) (lf 103367511432038389123694614) (lf 139646432993308) (lf 1144013269854945332)) (node (lf 10478164998020038606868) (lf 7047274535) (lf 117653516173379) (lf 138555109113934)) (node (lf 135801968418967) (lf 9150688575524852891828) (lf 6443073564) (lf 135801968418967)) (node (lf 1630279) (lf 3490077) (lf 819749695282135084) (lf 1630279))) (node (node (lf 11476787339) (lf 2056413) (lf 954857684640227372) (lf 136352864206912)) (node (lf 1035923583015338118) (lf 1941613) (lf 139646433230915) (lf 7674476113383164837896)) (node (lf 1564861) (lf 140204310323383) (lf 95669054717996) (lf 1564861)) (node (lf 4899512329) (lf 3473729) (lf 1144008871808450604) (lf 4899512329))) (node (node (lf 3288457229) (lf 6510338135) (lf 963869282075697204) (lf 1144030862041055296)) (node (lf 91277957943850287122169894) (lf 1144045712696983726) (lf 94563234840604) (lf 7231916387398939181068)) (node (lf 8389107741) (lf 2089211) (lf 14362001472) (lf 8389107741)) (node (lf 100344827939109294114947084) (lf 3424599) (lf 819750796135940142) (lf 100344827939109294114947084))) (node (node (lf 14295670933) (lf 1990885) (lf 117660831105088) (lf 16643637324)) (node (lf 1482805) (lf 2007157) (lf 1144013269854748700) (lf 1482805)) (node (lf 565315) (lf 8523849825) (lf 2031712) (lf 565315)) (node (lf 6510223433) (lf 3539325) (lf 136351119425582) (lf 6510223433))))) (node (node (node (node (lf 1597573) (lf 16309199059) (lf 3342721) (lf 136351119573038)) (node (lf 1499287) (lf 1990891) (lf 138546787147840) (lf 1144031961552699468)) (node (lf 134702322573477) (lf 139104664576213) (lf 5235015708) (lf 134702322573477)) (node (lf 1630403) (lf 3482023) (lf 139654889193596) (lf 1630403))) (node (node (lf 13355786375) (lf 1108003719927611542) (lf 1335360) (lf 1135043457619820596)) (node (lf 1351843) (lf 16577781959) (lf 963886881576763476) (lf 1144031961552781398)) (node (lf 1515577) (lf 136905775538391) (lf 139646433083420) (lf 1515577)) (node (lf 1035945575395639430) (lf 3408175) (lf 963864884029161516) (lf 1035945575395639430))) (node (node (lf 42334217805837) (lf 1810525) (lf 1144008871808360492) (lf 16643620928)) (node (lf 15772000427) (lf 16980484325) (lf 1144052852273938499) (lf 7674728314962298044424)) (node (lf 1466539) (lf 9372058511608756486326) (lf 138550143057966) (lf 1466539)) (node (lf 1044949476249747652) (lf 3375437) (lf 1144008871808598060) (lf 1044949476249747652))) (node (node (lf 3288440841) (lf 8523604047) (lf 1135007169977540662) (lf 138555109113920)) (node (lf 3288719405) (lf 16040927409) (lf 95661806960668) (lf 7674728317161321299980)) (node (lf 4362592303) (lf 1139548161054703836) (lf 139651399532616) (lf 4362592303)) (node (lf 100949364644900102929465358) (lf 3539291) (lf 95662746632238) (lf 100949364644900102929465358)))) (node (node (node (lf 1335435) (lf 1098999269653364932) (lf 116553870237724) (lf 9372080992216517935150)) (node (lf 1237141) (lf 16443580645) (lf 954873077803057219) (lf 139654620758092)) (node (lf 9002839869819446395028) (lf 139104933028021) (lf 16643522588) (lf 9002839869819446395028)) (node (lf 46734412161093) (lf 3375377) (lf 783720899605282860) (lf 46734412161093))) (node (node (lf 13356032135) (lf 6510256201) (lf 1597536) (lf 9371846809433940754486)) (node (lf 29140078338053) (lf 16712016103) (lf 1144030862041055299) (lf 1144052852273938528)) (node (lf 16711622839) (lf 140204444672183) (lf 136353803845660) (lf 16711622839)) (node (lf 40136939708425) (lf 3359035) (lf 9371846803936382615596) (lf 40136939708425))) (node (node (lf 11543879812) (lf 6241820749) (lf 95663954616366) (lf 16643637312)) (node (lf 90671650296583557193433100) (lf 69826438291535) (lf 786460) (lf 6493893502061884063756)) (node (lf 4362575901) (lf 1121531563521933496) (lf 138550545711156) (lf 4362575901)) (node (lf 1044949476249731208) (lf 3408207) (lf 7822230230848925761582) (lf 1044949476249731208))) (node (node (lf 1225023080049508360) (lf 794719) (lf 13086851136) (lf 1144024264971223112)) (node (lf 11879694508) (lf 130857723297968) (lf 136351119163420) (lf 8560226107782356140102)) (node (lf 12819292335) (lf 9335178535360133824700) (lf 16912449614) (lf 12819292335)) (node (lf 44535523156041) (lf 3178857) (lf 1135002771931004974) (lf 44535523156041)))) (node (node (node (lf 13221568645) (lf 5839151175) (lf 13087014940) (lf 136351521964084)) (node (lf 1515657) (lf 16443547845) (lf 1135017070347386952) (lf 136353803845710)) (node (lf 93696104730989123407855638) (lf 139104664461525) (lf 1144024264971190300) (lf 93696104730989123407855638)) (node (lf 954873085387358340) (lf 3391773) (lf 7822230229749414133804) (lf 954873085387358340))) (node (node (lf 13490004101) (lf 1827037) (lf 17046683715) (lf 1144014369366589494)) (node (lf 1026919682161262724) (lf 16040943819) (lf 1144031961552699459) (lf 1044943973456347206)) (node (lf 417835) (lf 140204310421719) (lf 138555109113884) (lf 417835)) (node (lf 57729259986953) (lf 3375425) (lf 136350985191468) (lf 57729259986953))) (node (node (lf 11745222791) (lf 6241755165) (lf 98960543318068) (lf 116554675683392)) (node (lf 8707709976289488486540) (lf 17114718439) (lf 819749693805658140) (lf 6493992581253686394892)) (node (lf 8389107765) (lf 1024123) (lf 622656) (lf 8389107765)) (node (lf 59928820162629) (lf 3375445) (lf 819750794927980590) (lf 59928820162629))) (node (node (lf 945853788350218387) (lf 106994141370981130044981282) (lf 116553870237760) (lf 963880277863219272)) (node (lf 12282388627) (lf 16577880275) (lf 963869282075574300) (lf 12282388627)) (node (lf 17114325167) (lf 1148555360443678910) (lf 14362083414) (lf 17114325167)) (node (lf 6510223439) (lf 3449251) (lf 95662746730542) (lf 6510223439)))) (node (node (node (lf 13221798021) (lf 135804116066455) (lf 11544059948) (lf 954862082686828596)) (node (lf 10478164998020038606860) (lf 16040927463) (lf 6443089987) (lf 139654620758094)) (node (lf 7010591510958326464662) (lf 9298262528114529304756) (lf 16643620892) (lf 7010591510958326464662)) (node (lf 47834058006599) (lf 3522845) (lf 900814488306450476) (lf 47834058006599))) (node (node (lf 13624270987) (lf 1827027) (lf 963864884029186092) (lf 1144024264971190336)) (node (lf 1400875) (lf 59930564993069) (lf 139651063988320) (lf 6493893499862860808200)) (node (lf 1548467) (lf 140204310192311) (lf 11543248940) (lf 1548467)) (node (lf 57729259970569) (lf 3506497) (lf 9371900847131911159852) (lf 57729259970569))) (node (node (lf 5435940877) (lf 6510338127) (lf 98962489499700) (lf 117654187327552)) (node (lf 91277957943850287122169870) (lf 16040960233) (lf 963864884028997660) (lf 7305703363693911605260)) (node (lf 12685058221) (lf 2056435) (lf 786496) (lf 12685058221)) (node (lf 100344827939107644646129676) (lf 3359067) (lf 1116992774823395374) (lf 100344827939107644646129676))) (node (node (lf 954862087049461892) (lf 1876163) (lf 6442999872) (lf 139646433083468)) (node (lf 31339638579237) (lf 68727329169461) (lf 100060658843676) (lf 31339638579237)) (node (lf 581699) (lf 8523849793) (lf 16912449632) (lf 581699)) (node (lf 1712328) (lf 3383707) (lf 9371900848231422787630) (lf 1712328))))))
set_option maxRecDepth 524288 in
private def p11797 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x68c0598190810705e40af835d0dfa013c13682d705a6014425080a304621ce40428083016203d41fe80b3051502c60af8149021202c41ec415b82b60a1c196857c82b703a40bc815f06ba1bf439882d705a60b34143815b0e761d020adc15b06891d06217828b06270c4c1588354816702cc189810e87fb03d416b8345050d0cf62c785f309da09641d081f50bf500a60798028818b16ec3938524805305cc1ae811f010e05241d880c500520162005c33d0a9a1604222800a87830e8c1cd43a780a20ec2005c00b0af9056e0a880f505ea052408680bf00f2037c1d383970781002e0bc82b30e76013c1aa82d305ae0bf4189800b02be110439f8727073e0ff40ad85688e7f013c169841708261c52005c287065a013c16b81790e760c4c169800b0dfe0acc136835d0dfa1cbc09280a30122072a1dfc44105160304228439387260efa397c04f05ae0b4c38a800b0e5d171631a86070b8a14cc0b382c381820b0c39344458e3e16021e0c3c10a6502d607a82fa8037042c086801b01691106220844505151cf618983548e7703d4182821e810b09b404280a28e7309b404780a285870b0c1ca433d8e66153219cc33d06711cde0138001002e1bfc0e6473581d61502399c1310af918d607480eb0b1d177631a80550bb91cc60b381650bb91cbe00880588e5b03d40a4472b8a521c64340427d84fa09e41a244a18942015422842f781d215120e7c2f70515033601183b0804f073c0e380270dfd00f601e80cc86730ce414541dd83e60772394c0c705751c9e12c83fe86670ca4199828a8e4b037c1d283b68e3b030c06942d985aa0b6414543bb82b20eea384c1f10e110f860ac83e08e37058438e425582ba1c6a0adc15b04a90f8612b83e087c7095c1f183e080fb058403e831b02191c8e0a680eb02f51c8612983fe8e33095c38c471f85b6013a11ac1d1049e08d208fc08702e2047a38ec30f05391c6e12c809e8e33010c04f471782ee0b6c1bb41918656064238ac17904da013c0ea82d703210ec60bc83b0814b0454052400b801a002a05ec19d039500be01780bc84430cb4110471386020bea388c185030e072a387c30d05591c3620f804108110cfe12d8161067d0f86023809e877707c41258047013e0f84384422584d60cd40468224875b0eb41dd470b856e0912384c24b03b91c1e16382c505151bd6184831905150c7612e82610cc50a0e141827906391bb612683ff82b2010404f41af8dda1b340d786ee87ef053407283f687f70cb413481d487ef030406843e585b605dc38142ff85fe04121e5c0df07ca079a1b2c32f03a90b0e1d280de84ab0b0c12a836487130e241e543f385b616da0eec1d103b90fb618782ac87d70b241b64111854e04421f3c153049e011c03d80a087cb0ea41ea43e186f20e6a143c17904da075213dc28704f60c721efc07d02190f4e14c80b6879308dc112413b874604ea1e1c0f9040d0ed618a820e81ef05cc0a4407781ee01da1d9c12f02450ec613680a28743056437a4125830a049219fc35b067d0c1e0f88306813b026c04e436586ae0d9204fc09b013d028604d80a0822f04a408b437386b20dca1cfc3c3073d0e4e1f583d2871b0ed41c6437987e60f221bac3f307250da61fd836886d70ffc1b5427787da09da11ac3e704690dbe1f2823486d70f7c11a436987c208d209dc3b10275081e1af8206832f06140cb4291830a0a4217dc35f05f5033605580cc86cf0d741ba41d586ba0de20c4c18903a902de05380b6816b029c05a419b830a066a15dc36105750ab61ad836a853b0d6c1b441e186b60d9a07dc0ad01f506561ad836e81b706140ca40b982e60782027c35d009d007e0c2801e814b0a7405282ad0171035606a814101b50e761ce813b07d60eca156c3a105590f8e37c817a87bb08d41ee83f707c510160178404875f0ffc1d7813a85430cd40914229866a089a0d2c2a1030e0acc0d24191864a0a2a00ac17d002a064200ec01d0131089e113823f04511bde01786f6824b0bd414b828a8247048c0a1812483470de416e4111830e068a087c111027e043a382c08904d60892380c7010b0f0e0c1c085868e0315fc1bf8580847b08f411b817306f116de197829a87470fcc1d1451f8182037a1f7c2f5063900ee02c80c5007603621d6c3f707590fa601d8048840f081c17d43d981560314009400b80160a2a1d0c3a107dd0dee1fb83d8867f0c6c1b5430783a2092c0ec4231811209ac051404f84da05e41bd404d809a000c02741e186ba09a419f837883b70c5c183828a834f076c11881e0832f00740cb402d805a069a10fc35d064a0de411f82fa834f061c10f82a7034d0a461488194855304bc1a9429b82e60dda05ec2a9015202f20ccc5b70a3e0114271401f8536007c0cc43c587d20f1237bc1870e010f4637b83d08e070d741bd47018552069237fc187034d10160c382a9034d0f361ff83cc87eb0fd4202436d86b60db21edc3ff07b50e1e1c383d087170e2c1e681e887570eac1fb839886ef0d741bb46fd815602b40a446fb8186035a08bc165022d1be61dc839787f60e5a1fcc189031609121e0c09b04b2027208bc0f1022d0e861fc83a087130e241e043a987120ea237bc3f308050e961ff83a48427081410946f58136010404f86f380e21bc61cb83fb072116de02080430b6d) (ReplayFast.packedGroup 6 0xacc38840cd85921c7204bc26b0529024600380cd08d602440c3818503160acc0e580970126084204bc187000e033423581850566072c0df80fd06c609fc144831f012e056a110c2e9009d07b60f383cd072906fe066818503160efc1be809108b212341da81b908f206f6115847c819b0e0c2174091881a1204003846b030e061424282b30396071c01881ed08de11cc021809104b61224066839b06ea01bc02a844b06fa1c7c2464091846e12040c3818b08f208ac04841ab873e08d2048c47d0122088a01cc37d0911001e0d581a9001a001c01c41ab835606a40ff4101861a06140c58100837309a411041ab837a061c0c281aa810706fc04141ab83561b140d886c6835706e40d586c8837b06f41d74221830e062c11043bf801611821d7c187030a070c0da86ea875b08ac2ba43ab8e0215942af837d0ac508761ee821c825703cc09583de82ef05dc1bb42cb82aa027214bc163059509961308264845305641f1416b82d617520cdc16902ce05942f0406d811608a2032c065092a08ac2484065845a08bc2534061852e066a02ec05b00c2017403286bc80d701b403586b88197032c15d436581ce16b21b0c0e901d6164a1afc63f045e19720fec1fb03fa14520cac2c90329065e12683a0821f053c04f40db81b6136407484d481b703ac07384e6803f007c06d8197052e043a1a1c51300861922181c24d0496092428c410782be041a17bc41f01d6109a14fc6a904561a92149c29301b503de1ae80f301ed05260a48660852b02241114115822a1b6a142c04309b1091607385ea80ff01fc2a180e70a7d0526115865880ff03ac074853c80130a24142834480030024000807e82770c0c14f40a384b60bda03ac0a300ea052208ec5510a9a04a42af4075823a01d208bc165022d02de1e980b7052a0a72001c0030275073e1fc81cf04890be61f781d485970b2c07dc30b053901d603a82f901f5083e13380550685040612d820e81ff0c541ef40a1813603fc08080a0869f025c0e5410b82d6042a082c0f102090d0e16881e6867b058c0a441898de2053208bc129022d04160aa810504a500fe01f818885ff055412983ab05fd0c8e16480d30539099613282670d29042e132810a86370cd41a9431984b61c3a0f3c1d103e6079a082c07b02090c4e02c80a28623021c1d843058616078217bc30d03c104ee0008058811b05c404641018206040409d80ce81ff054c07f428385ea0a0c1a1413782ce1c8a07fc39507360ebc1d1813701fe033a017c335011600ba08bc2f7022d0bfe03d82fe85ef0eb40bd42c386220d52129c15504a601ec04e41058756041214fc3110515034e06b80d300320f4a024c00f000a0122119c30f02b5045636c81150da906560b0831b04b606520d6c16502f5042e191837280d30d7c396406382c20fb202fc10b0d55016e02f806900b6018c37041a781020e9a085c10b0d5905ce0b9836482bb05b402a82d104ce07cc0e883ca82170dfc332401b82160a5400d40d1878203420adc2b306a90236135808d014505360f9814780aa01c2083c147020e034a089c2f70abd04260af831905960a72066c15d0e3103161048327060a02d2041c1ad0d91009601280cc80d31afc36780690dd1017e35f86bb00be1b0a005c00b0abd01f61978286801708cc39a823300fa002c0b48083024e04c408983b9072e0312041c1a7046615f4187871b010610bc05680f50e0e0abc1aa408382c20c3c38d82c7003501f60a7814d09c1002e2be807d0016056c18780830b8e14d402081610e360ab415e824702121a2c1cd837903ba1a6a0adc57d03f2002a086c2df06a9020e1878161055a08dc1f2400b80161abc38f807d8afa04c4005815b01e60a7c187816100fa04340858079014e0b0c25f85350c121a8c0a78253013a0e6c1d1871b057a0a54345804307ee020c2e342c3865e08f4156429f8d5e05cc19781f5810e04820adc581034e15f41878161055a08cc31a823704721c6c39881310016056c16382c503ea04241ca83a5053e0a1c0bc8739064a1bf4397429f8e360b14163830f02c20ab411b810f021a029c0a180f503aa1c0c1958191059a0efc22884a101bd08ce0d3857d03f30b2438d41f5882e104c0c88367069e02d414f828a834f002c2bf41a3809e0b4c38a410984b604220adc35d06b61aba091c14f01d60f8a089c17b0e46053c2704109829e1cac38c87210b6903760a78718818b14cc38c868880171ccc00540b383f2063c0d3400b80160dfc22240b182ea08c2042c091076100be091802f0451020e0b8808702420ccc014c361018e0522005c00b06c61c02011c0230071002e02782cd0052002c0b980f3010e0ec40908051065e1712005c731005218d402782cd01fa0dc4005826d02f2020c02885dd014608c404080850b1e17cc2fd84ed0c0207d4393819f04c60e541e683db03c608cc10e8321050d02160a8835700aa03142dd8525072a0e5c060809b074a0ebc1dc80dd022605ea041c0290c6a03f41b8800b067a013c0bc8731005218d416b82d3059a171439d80830e7e0b0c220408386261712014c15f0052013c16b82d301fa0dc4005835d04da05e4041815b0be60214303832d0345021627682590bf607d4228817902be0d7437e826d05ae0b4c16681510c02067c13181e9079e0e5c04e80790c0e)) (q (ReplayFast.packedGroup 6 0xb6c0f18453079e0f540b38369075204e409a823100a203a406f413b84b601640f04135850e0b4c16b800f04e2015c0bf8241005a096c02c86b505c20782066c00f00ae0e0402784c280f3015c0078079070205e426140798906015e09a805704fe003c126809b03060604245835904c20df41b58487072a01e410f827f04b606fc23683e1087501e613f800f049a06040c1809b06d60e5409d827f001e093419f80cd08ae01e4165413b88ee094c0628456826b003c09a825d04be099a09ac05706e209ac143818706560ac4016813504fe026c007824d03720f3c02782cd04e2081c238413584ea09cc0bf8357070a0fd41f882ab0d6d00b637f802d00560ec207cc32f02e608fc072823d0b6e0b5c1698091060a00e2072c0f90e25015e0078383070203940b2805703b601f4233405782ca059c09a805702ca059c03e871f0891015e13f800f049a026c0be8183030211542348057096e0a2412e825b01460dac0df82bd09360f1c0ef844680af023402b80a7034a01b2072c00f0702039421b40c5818a1c6c187813101220cc41a840e584d6003c1c181bb01ca12b411584b481cb06ec007838104fe093414480e5027608cc252843f04a608441cc82fd06f60832119c00f045610f40dec297030d0396072813a80c70d6c031871b02c20c3c11c8237058e0b140de812502860bec1b382d7012104ee007813b094a116c1168131061e056c247413b801e08ac117845d092604c411940e5885609fc0a7800f045a08ac24782b30276118c094828b072e0ee40bd80e50e3e1132145c00f0dda09fa144c00f095e08ac25b41bb801e0e041c1827f049a05f40c08289098e096c05181bf057a126c223804703760f82144c0a5001e0e0c21941bb83760e6a109c0a3000a0b1c16281d586620c9c01c400f83aa12e423f800f097a0d6413f809b02fa060c0c0837f0976126412b836b072a0f1c1eb821308be1c6c0fc82bd0886077e02381de842709fc12b8213088606fc108825b05fa0834254421384fe095c0be8181008e0f9c0ef84a9057a028a0eac00f042612f2007c47f03aa12ec13f84b900fa0a1c23283250656059424c871f030e024422782970e36110c22f80e5001d0876169818c83ab127c0bc826d03aa1c0c25c8321065a0b34258827f04b20d5c04d818302fe0604131836f043a0e1c04083a703d5087613f825906ae026c0c1817f03020872106c27f02fa060c03d820c84ff105420c8289082208ac207827f08360e0c205428988160e04135841c84ff102c1c080a50839099e0bc83fb09390906259822b0955087e23d822b08ed084e133849e80cf0b5c033420782fe060412f81e280230b5c00841e782f208c20edc3830702131a090c3010241073e02a83ca83770de40ef405f80be06ec1c183810d6106ee02f866706fa19a2069c0c301da034a0dcc18103060da20dbc593070216220aec0c101ce0572081c257074100160028102814b0014052408f800a023a003c005000d01ae002806a8027001400941a3800a06e2068c00501a1064600281ce830f00140d14185800a0642092c005030d04860028184820300140804091800a0242032c00500c9047e002812480b3001402c403980720016002842708620e0c216411782ea012a08ac32901f20482081c25b061a028c16382c5055a0d3409f82af040e00e207fc2b10585038607686fa800f16dc097832f05a60b5c0038350814b076c18681b680430084052409583ee0252041c1bb0105022e097808a819b096c0f340a182b20282056c14b022d02ae09880fe814f04bc18d408f84d203440ea404b86b60cf2024c1630199003e0948228800b00140b180ab014e0b2402480d8800b0014007804b011d02560738055032d023e04780ef0e3e0252054c1550e31023e17b80a90156029c047870d0da61b5c2168427083e10a420481fb032e0144056813d02c2038421184210206087a056c2130129023e056808e812b10b421383810869023e17b80a9012a023c212841f0852011408a40ad815202b404a811e805f04bc017421f82ce08a2109c35d02f21bf20f6c0f105fd022e04582a083cf0c3410940cd81da03320edc32b064a0244051418d858a0634381823704820db40a082ba831b04f40a2836d020b08ec15d406b83220a6a033c33b00690176094810480b7016c02e806b0d82019c3684147808a010c27240bd83da1c62037c0e9028d00c60e881f306ea0de41c3806f03b20794018818d0179034619d8337007100de02080d10dd900d61348366802700dc01a8012837b0ab411b81d50dfa061a0dcc2b5054a00e20dbc319014604fc09e821f06ee0b5c048413b865e0aa207bc34501ee0d02003c0070275068e00381a28323001c19c4187800e06420c2c00705b1040600383328123001c3834065800e1bd202cc00703b500e6003828a8027001c009401184d20cb41b3400d8d1e0e043234007885e001c2178039001a1234003842e801b003423c842f030e06f2006c42f001a0404003801080730e0421c4011890a0e04262400d870200e2004c1b70d8d001e00481b9001a004438f8059010a06140038091092e0404032419f833e078a004c28703ce0224043800884d705e41fd41e7801a004413681790e3e0c4a0c5c05503cd061e0c3818b012d08460b182c9053906fe0b183ea830b) (ReplayFast.packedGroup 6 0x13d20d7c26b09f9067e07a810d070206bc025819f014a06cc115859683670254115861e835f09ac0cfc599012a188a086c131061e0e0419f871b033e0434296815b035708bc28b419f8e360af419f8381061e04c4074812b033e0436086804e833f16fc0ad822f0b5d04ae060803681eb03d41c1854e81eb06ec2c340ab82620c54055812b06a20d5407a82af068d02660978098830b0b8c02741458d9a06cc36440d78e6e018206ac0d501ae0a640a282f882770874143804f054604ea035c2c5058e02440ea817680b3087403580588217042c1e8819e816b07441ac8257013608041b48401079e0dcc10c81ea80b3087409d8059058e0614048406780ce02d2041c2270106068c1b64185830a0f0a0d2c24f03a207bc0d2419f84c607440f7819e8343026c1f3820103550676149829105e504d60e8805503e6098c1e5412d826a191a035c27905ae01aa079c1f900370584187871b025a03cc00d419b84220874143804f05460192002c0a3000a0b1c1628100831b0c041a64117822e04920c5c6530776144a0c4c1890b5a0e0c2e5418987020df42d5418384be0984329417784121c4a0b5c157070614ea0b2c5c9070216a20abc51106fa144a065c0cb0a25053612f85bc8213026c1ce83fe8207042432740e581d6040a063c14b018d03360fc80cc81c3006402540d18652039201bc159006d02d610e816101c2019411c829d058e024406880b4826b0e0c3464117870204d2084c3830d3903860b080650559034e329837d0ca1032e1f085ac816f17bc1be85f0812f19741be865a811b162402285e480df0d942f8405d83a6032a015c355038e073400b8060803301742b0802b00ba0e04046821102120c240878035001a14e434f80dd00860e6c1ba806f0032183201ac21d01a200e416b8034811b0e0c02f868d0a6e09a41f280dd0086182c1cd80e9029a1a72044c3830b0500ae04481630592084406980e10112017401582c9042206fc12d81570472058c08b808d000602dc04b81a1007500ae02e8089042206fc12d827b04720b240b1802a82af1964117863c822f0a0c38240e181120844164816301a601740878381011208440df825b04f608e416481630056003434f8539022e076c306402b850e079c0688299007600ac04b40c782ae0554288408980ba017c05c826907ca15841c186390d1a189c30581650252052c074817b076e013c1e6869d059a097c0c5405d82ee017409280e104c206fc11d8237047207e4066829705920224382822504460c840ea816b033a031c15d82cd06e610042018397070e060c0f481e300aa07442f241838c821844054850682ef09ac1d540e184d601742b2406d814e0acc036405d82ee0a5c1088301030606fc11d823704720bf40fc80cd0592037c1c080890e0a089411181d5033a031c15d82cd031a052c0c4825f01c2066c02e863102fa17820cdc68302fa17fa070c14b033613c4290850101d20154094817b072603820c6c61d0c46174c27e825f00aa053c05e41898a4e1a4c02e86368307004410e803883030acc018417784d6161a0b9c16502ce175a070c25f03a207c40f2404980a208c200cc16302ea012407080190461045e31486a504a614e2045c0c3022d006600c83e8807f0adc01f406d80da1bdc045408384720f22004c1af01060024375416b82da05aa09ac1f703f619fa070c2c901c104960fb81fb0c81043e0fb81fb0cf9037e0b183188097012c2bb40cd82c60b24069821081630b6c0c683e5046e1c5c1958325024a0244182404b82ee0e04025871f0af5012e06f804b02ee0e0405880cd021e1a1c29885c30d32181402a8102819b14bc0668602821f013c166808f02ee0e040b9804b0162037c0c0818300c603e40c381df026a0ac40dc810f0312146a0dcc397077206e40bd418989be13ac29180c104be07440e7404b82ee0e0404782110592058c0b980ed018605d4025810701a505ce10286870a621a640b986050086062406e4205850e013c17a82cd05ae0b4c01c80650616077c342852f0d2e180c12f817d80aa02f20bbc6450a16010c04d8183011e05dc331831d06b219840be85a70dda0e541cd83790c9a07441dd830706d60af410580a30ca905f60b182c9042207e430980d3015217ac1ca83cd02f905de38f804f0c9a17ac16682d705a6097c04a80550b4e02f4108815500ca184a092c12502ed077e0a7814b09ed05361ba814c83070934125851a811f023c2bc40b1816208120b9c66301d21812047c17303be081c38f808f0305081e047865e840b163407485a683bf157407483830c01076e021839b06ea01ba0ecc155013d05ce0b985788377061c15881310e7906e60938354834b063c0ec417382e615da0c1c37f0d4d04d60b3813482e70e0c32f808f02e506060c080450086137a0c0c5b30082146a0b9c6450cbe17ac28581fb008605cc02a864c82ff0614143400f801e09da0bec20f0c9905ce37982548273071c1538026826b05942ed408f8e3e023a07bc0e902ce0304392872281bf07dc0fd867a80d301a407b40cd8d2e02542e040b181d60912047c37d0706198a016c2a7005901e602880b080af09a4102825b06b607841b68317027a023c3858702801f015c241807900ae003c13f824d0136060c0bf818107060e0426084c30946097c13880cd059a))) (q (q (ReplayFast.packedGroup 6 0x2400d801f00660334017803501d61bb41cb83b900a60eb402580370566029c2a9403780d603d201ac3030c92025c32e81830ca60d0c1cd822b06be012c159803180f200c2017c009003e00cc051830d0426001415e804b005e0e04265855707761562017c02f01d600d429085270a02092c02281dd0712014a01ac0eb0dda00dc1cb822d02660ee43918053024e056c317402f83161922012c03500b1007e004803e8037002401780e1007a007c00d80df004a0e0411585fe807b00bc0708009007a0e0401981bf048e096c26980e904561a0c0fd804300220154349403d805e03840048033037e096c01e822b0a12190c0548395079a083c325403d84561972017c009005e00f41c0854880a704a4023403d801200bc0db84e70be209841ac801b00ae179401e85e9006a179a01ec0a3057a0eec2f3403380120eaa017c033070200bc26c85a100fe09340fd8043002201542d1402f80660e04017850502ba141a017c0c102a600cc0b6838106b2093404a812b02120af40788057007a028c325862b045600ba01ec00900cd00ce004806f0066139412685b90196010c00880550b7900be017804a80670024269804d00b60d8c004806f00ae09341ff812b072e0af41dc80a30066059c09b812701de00f2019c0410182054c12683ff07360e8c06780af06ea002432483850cba07ec203801100e60e34029822f0065016e004818900d2025403340578012007c0048165009e025402b80090d3d016634f80578702193a027c50f070214e201fc1470ac100f607380c100821b6c35980a0807704bc016c10106a5004637981d880130224004871f002217b40448009005a012c0f380e10e3e014400881250b52143c0738196805b1c7c008804f050e0854016805904b609f40df804d007d00b610a871f0292004600881bd014a012c01280ff045602cc04a8508804b08ac2f440098296022404f871f009e0b3402b80b90096018c1888051001202c427780bd0bf1002604480570622014410e817f013e016408180b9005a012c02782cd02ce03a401e871f00060b1c02782cd050e0a8c136821d01fa058c108810f07d2047c147829901aa0364056803b044202fc0128009026a07243364057809e0a1c15180890e3e027c02d804b01c20cdc0f3809100a2015c08180710bfa13bc2c881f701d60e82038c09f0112016c025804f050e0a8c19b809100ae040c0f380e100a20b340b380e9007b043c0cc8071071e0e441d28397007a0764271405b809e0b3414382a30642022438f809f042a09f41a282f50422043c026803f0102177c2fe859101d6023a01fc2a304da08741ae825b027606440c282e1007e016a058c059015b08ac348409f8112004402580f9014a06f40588287009e0c841668081013e07dc03f808f04561762047c0ad034e023a04fc1730bae162c2fb84e90252048a040c25d0296059c074808103ee0154047809f012a030409a84fe813f167405e84d6811f097404f4081810208ac319408181d204a402380ad077202041cb83b100a203dc2d880dd09b9022604780890ac1023e135808e813f04a40568047076e086c1c5408f818e023c12e871f009e00b4166822d0456027c06984cb0ab205f42ab40d3830e0ac42f185e901a6064c1a7409f809e0b34063838309a2151c2b5817d0add011e0a581ac806b05641258047013e0e6c1bc839f013600d207ac683045e19ba035c04707c20e6c2b885750ace0de40d24035821608d2008c01107f6050c09e80f500d603ec01a402d805a0a1a0a3c3810b09042e105830681ff1934115864a80df0d8403740f5864e05da06dc16306450216126824b09b5016e042805a81a703fc0c340cb83f616e205bc5bf0456170a059c5a50456169a055c1470b71025e0658648811b0bac14e406982d60e040ab406781a60e0c1c086a0807b039c28f401f80ce17b200dc069016d006600c803d0b9a006c2f885ed003e0df40fc85ee803f17b4098801b0be217942c4808d09ce0df41f085ef07360c3c38d833f06f20af42f4815b0166178a00dc1bb0bd9006600c803d0a95006601e80190376158200cc03d0036007c00c805f032a052200fc01f02ca0254327401b807a159401e801f01b6012c00d815f03f202ac11580968037036c025837d026203d416880950b560c3c00d815b0b42166c085859e81eb034c2d1871b0182039c07a40db803203140c4809501a5007e287813102ae0c3c19f871b02b6141428481f90a06007c0fe84d9009a036c0c780450dba0bac373414d831e155a096c22b045a18ea095c0e7025503d615e803680d30e041c1860e80cf0e04306406584c2097c293406384ba097c34b403d80ca018c2e8806500c60e041c1860d0c16066c01e406580c601941c08629009e188427d82cd04be01540a780bd0c35019607a806300ca00641c0833f03360a7a032c0f500c60e04096803d850e013c0bc804d02c2087403382d700d2019401e829d010a0614170805a825b1a7c0b280950a710436130814c82070934124852a81eb018c02f80f5009e053c166810304be015405e812c81eb0e0c29b406380c603d407081f901be06f41c0822b0c49018e07a810d00c603d41c085d304d60294025822b0b9d018e187813100c6056c19f83810bea08bc2ff410d81ea04341c0819f035e012c27e80a50456) (ReplayFast.packedGroup 5 0x19c0a7804e808f052c0aa8052808b002c004806300ae00dc01e800f008e1c62021c059008a00da00fc01f001d0106021804100c9011601a800f007a03ac114803f82d2059c00d871f00b500d60078051001600f4004804500220fcc00d837f002a001401f8359006a01b413281a1009501460058062808b002c004801100fa00d400d815d00b50106022804100a1010e0218045099100760a780dd013a01a403d8070802f005c00e40478df2011a044c089038607040d886ca811305140e281b50ddd0026004811c810b0024089408180121cc203cc0090c5901ce004867280e30024340406f8012195a035c0090ced01a6004861880cf002430a4065801216d2031c0090a99016e004854480b300242a0405780121542029c0090a190146004851c809f002427c4049801214a201fc0090ae500f600484ce806f00242b44035801215b2019c0090cf100c60048670805f00243354025801217ca006c1010019007e0048734803700242c0401986c60eaa00ac0090afd002e004800a802300242be400f8012157a006c087076500260078015070200c40088009061e04c40ad80c500960cfc115802e8013004400a83810062002400c8175067e003c00686a5009e05940fd822b006a039200ac01500620044187833f026203140ad812d00950056018801100120064007801502c9006610882c9011603b40834015801e0034027803100220cfc32c826f0cd20d64012400980120062008c0330702003c004801500620064066801102ea006c30e81fb01ca0144118804b0456189405182bd0776007a01ac049009500ce004854a8063003c1d5402f845a19d2008c0090021007e00486230702184200dc00909e60e0427e40158c2e0e0431440118b320e042ca400f80121c7c00c4009803600cc00f80cd0012003c0868085002200541c085bd09ca16e406e839b06f21c2415e8175014616fc05b822f046216bc0288180802b021408685ad0b4213642d183590152026c0e8839507360dac1bc8709060e0af410580a30b49004600883810155004614285a0801f00d41c084cb006a0e0401783030012045c00f801b002206a41598557001e1564376839b00820984018400f8dda0e6c1bc8375072a0f34130804101360e041ac804b01fe08ac0e883bb060e11d41b582bd05820afc101821703c60b3416782ef001e038c1e2801500e5004601a8009022e01041c0802f0606006c019801f019a01340ff812d009605d411880510022038c0ce86e70ab605342aa4035805e0c0c004801b0066007c066803501d600dc296852100ca149c02281ab056608ac02580a70a02014c01883bc806f)) (q (ReplayFast.packedGroup 4 0x60ff80170002021c04c40018002029c37f4017839601840978087002d008e012802100060ac415780230071009618080d104720782011c0ef02de032415d823b03c20db41a58349027e07d2010c00305e20bbc15981fe800b013400f8041025e1b6c02c8035006d000e1b18021008603e4079800305660abc16f82e70146001406680db05720b72002c01f0522013402086dd0dc21b940eb803680070d8c0218003058e0b1401d4003804e0d8c021800501e603e401082cd06b6029c097835506a60c2c02281110202009415c80890052058c0df823702e201d40018022805300841b1804305e604bc1aa804501dd00960198073099a01ac012803104ca05b402a80b5005d009e1b18043000a0084013812f0055009e1b18043004e0c2c0978354804f0a941b18043000a008402582f300a20c04022803900a60d4c0778163004e020c08d81190051009e06b802680a70cd406b813880a300841798363008608441a6810105aa03ba025c36300860b140d18101031900861b1804300a20c2c0ff81a905d20b84022871b05ca04bc053803b0572036c043804b00fe010402686e30dca1b6c36a828d0042086c36c84050dbd01461b18043009f04bc0ad81fe808b0c2c09040198032010e00a800b0086011c02280e3010a030c06d4047808e) (q (ReplayFast.packedGroup 3 0x2c0098043007a000c037807903da019a001c00b000a004c021871f0006011c01e808102f60ee41cb801c802701f4008400d8022000403e83aa800b0214002800b01c6007c061871f01b6017a002c71f00020eaa001c25104b20122000c36300860004164812f058a0b1c0b88087001a045404880bb01de0012000c12f0006000414b8025037e08ec3948039055e00b2000c00100260c2c011803a8027000c011804f05d90006001802305da0084000808d03c2050408240018006004c11c805d0502008c17680a301e60002009c00300ba0a0401182ed014603cc1b681410576090c000c1ff0002024c04380770025) (ReplayFast.packedGroup 1 0x44007800d00320004003803f0016010c002800902a205ec1dc8397007a037401b40018006006c007801300020042009c37f0029000e00580130012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11797 : (runProg 5 (evenMask 217) (s11797,get4 s11797 0) p11797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h64 h72 h76 h79 h80 h84 h102 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s11797 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z2084 45),Z3882,(R Z5572 u112 112)⟩,⟨Z512,(R u113 Z2511 113),(R (R Z4536 u96 96) u112 112),(R (R Z5797 u102 102) u112 112)⟩,⟨Z1310,Z2973,(R Z5137 u78 78),Z1310⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u64 Z3274 64),(R (R (R Z5411 u20 20) u84 84) u112 112),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u1 Z102 1),(R Z2236 u108 108),(R (R Z4258 u20 20) u84 84),(R (R Z5629 u60 60) u103 103)⟩,⟨Z696,(R u113 Z2604 113),(R (R Z4632 u103 103) u112 112),(R Z5837 u103 103)⟩,⟨Z1409,Z2999,(R (R Z5164 u78 78) u102 102),Z1409⟩,⟨Z1800,Z3498,(R (R Z5455 u96 96) u102 102),Z1800⟩⟩,⟨⟨(R u8 Z261 8),(R u109 Z2319 109),(R Z4350 u112 112),(R (R (R Z5717 u96 96) u102 102) u103 103)⟩,⟨(R u29 Z1044 29),Z2753,(R Z4723 u60 60),Z6740⟩,⟨(R u93 Z1486 93),Z3046,(R (R (R Z5322 u20 20) u84 84) u112 112),(R u93 Z1486 93)⟩,⟨(R u44 Z1835 44),Z3619,(R Z5496 u60 60),(R u44 Z1835 44)⟩⟩,⟨⟨(R u8 Z359 8),(R u45 Z2385 45),(R Z4452 u112 112),(R (R Z5740 u60 60) u96 96)⟩,⟨Z1195,(R u120 Z2869 120),(R (R Z5097 u78 78) u112 112),Z6974⟩,⟨(R u93 Z1533 93),(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z5370 u20 20) u60 60) u84 84) u96 96),(R u93 Z1533 93)⟩,⟨Z1950,Z3735,Z5531,Z1950⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u109 Z2121 109),(R (R (R Z4126 u20 20) u78 78) u84 84),(R Z5580 u112 112)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u113 Z2518 113),(R Z4548 u96 96),(R (R (R Z5808 u60 60) u102 102) u112 112)⟩,⟨Z1354,Z2979,(R (R Z5141 u78 78) u96 96),Z1354⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3339,(R Z5420 u96 96),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u65 Z126 65),(R Z2240 u108 108),(R (R (R Z4278 u20 20) u84 84) u102 102),(R Z5651 u60 60)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2617 113),(R Z4655 u112 112),(R Z5861 u60 60)⟩,⟨Z1414,Z3029,(R (R Z5173 u78 78) u112 112),Z1414⟩,⟨Z1818,Z3543,(R (R Z5461 u60 60) u96 96),Z1818⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R u45 Z2330 45),Z4375,(R (R Z5724 u96 96) u102 102)⟩,⟨(R u93 Z1083 93),(R u120 Z2775 120),(R (R (R Z5073 u20 20) u78 78) u84 84),Z6848⟩,⟨(R u93 (R Z1499 u77 77) 93),Z3080,(R (R Z5339 u20 20) u84 84),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z1867,Z3675,(R Z5507 u60 60),Z1867⟩⟩,⟨⟨(R u8 Z366 8),(R u109 Z2420 109),Z4511,(R (R Z5751 u60 60) u96 96)⟩,⟨(R u8 Z1209 8),(R u120 Z2876 120),(R (R Z5107 u78 78) u103 103),Z7110⟩,⟨(R u29 Z1557 29),(R Z3206 u128 128),(R (R (R (R Z5385 u20 20) u84 84) u102 102) u112 112),(R u29 Z1557 29)⟩,⟨Z2002,Z3756,(R Z5535 u96 96),Z2002⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2184 u108 108),(R Z4167 u78 78),(R (R Z5600 u96 96) u103 103)⟩,⟨(R u80 (R u76 Z596 76) 80),(R u113 Z2551 113),Z4564,(R (R Z5820 u60 60) u103 103)⟩,⟨Z1359,Z2986,(R (R Z5146 u78 78) u96 96),Z1359⟩,⟨Z1736,Z3393,(R Z5428 u60 60),Z1736⟩⟩,⟨⟨Z141,(R u45 Z2299 45),(R (R Z4306 u20 20) u84 84),(R Z5679 u102 102)⟩,⟨Z926,(R u120 Z2665 120),(R Z4675 u112 112),(R Z5872 u60 60)⟩,⟨(R u76 Z1455 76),Z3033,(R Z5182 u78 78),(R u76 Z1455 76)⟩,⟨(R u44 Z1823 44),Z3594,(R (R Z5473 u102 102) u103 103),(R u44 Z1823 44)⟩⟩,⟨⟨Z300,(R u45 Z2335 45),(R Z4404 u112 112),(R (R Z5730 u96 96) u103 103)⟩,⟨Z1119,Z2807,(R (R (R Z5086 u20 20) u78 78) u84 84),Z6893⟩,⟨(R u29 Z1504 29),(R (R Z3101 u108 108) u128 128),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u29 Z1504 29)⟩,⟨(R u45 Z1873 45),Z3684,(R Z5518 u60 60),(R u45 Z1873 45)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R u64 (R u44 Z2452 44) 64),(R (R Z4523 u96 96) u103 103),(R (R Z5763 u103 103) u112 112)⟩,⟨(R u29 Z1255 29),(R (R u120 Z2890 120) u128 128),(R Z5114 u78 78),(R u29 Z1255 29)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z3211,(R (R (R Z5396 u20 20) u84 84) u103 103),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2032,Z3795,(R Z5541 u96 96),Z2032⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u44 Z2197 44),(R (R Z4179 u60 60) u78 78),(R (R Z5620 u102 102) u112 112)⟩,⟨(R (R u76 Z615 76) u108 108),(R u113 Z2557 113),(R (R Z4603 u102 102) u112 112),(R Z5827 u103 103)⟩,⟨Z1389,Z2990,(R (R Z5158 u78 78) u102 102),Z1389⟩,⟨(R Z1761 u102 102),Z3454,Z5442,(R Z1761 u102 102)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u109 Z2314 109),(R (R Z4312 u20 20) u84 84),(R Z5705 u60 60)⟩,⟨(R Z960 u20 20),(R u113 Z2720 113),(R (R Z4699 u60 60) u112 112),Z6713⟩,⟨(R u29 Z1481 29),Z3038,(R (R Z5191 u60 60) u78 78),(R u29 Z1481 29)⟩,⟨(R u44 Z1829 44),Z3615,(R Z5480 u102 102),(R u44 Z1829 44)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R u45 Z2339 45),(R Z4428 u96 96),(R (R Z5735 u60 60) u96 96)⟩,⟨Z1146,(R u120 Z2820 120),(R (R Z5091 u78 78) u96 96),Z6959⟩,⟨(R u29 Z1508 29),(R u45 (R u29 Z3121 29) 45),(R (R (R (R Z5365 u20 20) u84 84) u96 96) u103 103),(R u29 Z1508 29)⟩,⟨Z1946,Z3710,Z5525,Z1946⟩⟩,⟨⟨Z459,(R u113 Z2506 113),(R Z4528 u96 96),(R Z5782 u112 112)⟩,⟨(R u93 Z1293 93),(R u113 Z2934 113),(R (R Z5122 u78 78) u112 112),(R u93 Z1293 93)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z3260 u128 128),(R (R Z5406 u20 20) u84 84),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u8 Z2043 8),Z3866,(R (R Z5556 u60 60) u102 102),(R u8 Z2043 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z2095 45),Z3884,(R Z5574 u60 60)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u113 Z2512 113),(R (R Z4543 u60 60) u96 96),(R Z5801 u102 102)⟩,⟨Z1321,Z2975,(R (R Z5138 u78 78) u96 96),Z1321⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u64 Z3280 64),(R (R (R Z5415 u20 20) u60 60) u84 84),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z115 65),(R Z2237 u108 108),(R (R Z4262 u20 20) u84 84),(R Z5631 u103 103)⟩,⟨(R u79 (R Z776 u77 77) 79),(R u113 Z2612 113),(R (R Z4639 u60 60) u103 103),(R Z5846 u112 112)⟩,⟨Z1410,Z3018,(R (R Z5166 u78 78) u103 103),Z1410⟩,⟨(R Z1812 u103 103),Z3531,(R (R Z5456 u96 96) u103 103),(R Z1812 u103 103)⟩⟩,⟨⟨(R u8 Z262 8),(R u109 Z2322 109),(R Z4351 u112 112),(R (R Z5718 u96 96) u102 102)⟩,⟨(R u93 Z1070 93),Z2754,(R Z4727 u60 60),Z6821⟩,⟨(R u93 Z1489 93),Z3047,(R (R (R Z5329 u20 20) u84 84) u96 96),(R u93 Z1489 93)⟩,⟨(R u44 Z1836 44),Z3620,Z5498,(R u44 Z1836 44)⟩⟩,⟨⟨(R u8 Z360 8),(R u45 Z2393 45),Z4487,(R Z5742 u96 96)⟩,⟨Z1201,(R u120 Z2870 120),(R (R Z5099 u60 60) u78 78),Z6976⟩,⟨(R u93 Z1535 93),Z3158,(R (R (R Z5371 u20 20) u84 84) u96 96),(R u93 Z1535 93)⟩,⟨Z1998,Z3737,(R Z5532 u96 96),Z1998⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u44 Z2138 44),(R (R Z4147 u78 78) u96 96),(R Z5584 u60 60)⟩,⟨(R u76 Z548 76),(R u113 Z2521 113),(R Z4551 u96 96),(R (R Z5810 u102 102) u112 112)⟩,⟨Z1355,Z2983,(R (R Z5142 u78 78) u96 96),Z1355⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3341,(R Z5423 u103 103),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u65 Z127 65),(R u44 Z2243 44),(R (R Z4291 u20 20) u84 84),(R (R Z5655 u96 96) u103 103)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4663 u60 60),(R (R Z5866 u60 60) u112 112)⟩,⟨(R u76 Z1442 76),Z3030,(R (R Z5175 u60 60) u78 78),(R u76 Z1442 76)⟩,⟨(R u44 Z1820 44),Z3566,(R Z5462 u96 96),(R u44 Z1820 44)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R u45 Z2331 45),(R Z4380 u96 96),(R (R Z5725 u96 96) u103 103)⟩,⟨(R u93 Z1088 93),Z2778,(R (R (R (R Z5077 u20 20) u78 78) u84 84) u96 96),Z6850⟩,⟨(R u29 Z1501 29),Z3093,(R (R (R Z5341 u20 20) u84 84) u96 96),(R u29 Z1501 29)⟩,⟨(R Z1868 u108 108),Z3679,Z5508,(R Z1868 u108 108)⟩⟩,⟨⟨(R u8 Z369 8),(R u109 (R u79 Z2421 79) 109),(R Z4516 u96 96),(R (R Z5756 u102 102) u112 112)⟩,⟨(R u8 Z1215 8),(R u120 Z2882 120),(R Z5109 u78 78),Z7733⟩,⟨(R u29 Z1566 29),(R Z3207 u128 128),(R (R (R Z5388 u20 20) u84 84) u102 102),(R u29 Z1566 29)⟩,⟨Z2003,Z3763,(R Z5536 u96 96),Z2003⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2185 u108 108),(R (R Z4170 u78 78) u112 112),(R Z5602 u96 96)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u113 Z2554 113),Z4567,(R Z5822 u103 103)⟩,⟨Z1362,Z2987,(R (R Z5147 u78 78) u96 96),Z1362⟩,⟨Z1752,Z3395,Z5430,Z1752⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u45 Z2306 45),(R (R Z4307 u20 20) u84 84),(R Z5680 u103 103)⟩,⟨Z927,(R u120 Z2671 120),(R Z4683 u60 60),Z6055⟩,⟨(R u29 Z1474 29),Z3034,(R (R (R Z5184 u60 60) u78 78) u112 112),(R u29 Z1474 29)⟩,⟨(R u44 Z1826 44),Z3595,(R Z5475 u102 102),(R u44 Z1826 44)⟩⟩,⟨⟨(R u8 Z306 8),(R u45 Z2336 45),(R Z4411 u60 60),(R (R Z5731 u96 96) u103 103)⟩,⟨Z1143,(R u120 Z2815 120),(R (R (R Z5087 u20 20) u78 78) u84 84),Z6905⟩,⟨(R u29 Z1505 29),(R (R Z3103 u108 108) u128 128),(R (R Z5362 u20 20) u84 84),(R u29 Z1505 29)⟩,⟨(R u109 Z1917 109),Z3686,Z5520,(R u109 Z1917 109)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R u49 Z2493 49),(R (R Z4524 u96 96) u103 103),(R Z5769 u112 112)⟩,⟨(R u93 Z1281 93),(R (R u120 Z2892 120) u128 128),(R (R Z5116 u78 78) u96 96),(R u93 Z1281 93)⟩,⟨(R u93 Z1592 93),Z3237,(R (R (R Z5398 u20 20) u84 84) u112 112),(R u93 Z1592 93)⟩,⟨(R u8 Z2034 8),Z3830,(R Z5546 u112 112),(R u8 Z2034 8)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u44 Z2198 44),(R Z4183 u78 78),(R (R Z5622 u60 60) u102 102)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u113 Z2558 113),(R Z4619 u102 102),(R (R Z5831 u103 103) u112 112)⟩,⟨Z1392,Z2991,(R (R Z5159 u78 78) u102 102),Z1392⟩,⟨(R Z1763 u102 102),Z3455,(R Z5443 u96 96),(R Z1763 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z2315 109),(R Z4327 u96 96),(R Z5710 u96 96)⟩,⟨Z980,Z2731,(R Z4703 u112 112),Z6719⟩,⟨(R u29 Z1483 29),Z3042,(R Z5192 u78 78),(R u29 Z1483 29)⟩,⟨Z1830,Z3616,(R (R Z5483 u103 103) u112 112),Z1830⟩⟩,⟨⟨(R u8 Z354 8),(R u109 Z2361 109),Z4443,(R Z5736 u96 96)⟩,⟨Z1147,(R u120 Z2822 120),(R (R Z5093 u78 78) u102 102),Z6971⟩,⟨(R u29 Z1509 29),(R u109 (R u93 Z3141 93) 109),(R (R (R Z5366 u20 20) u84 84) u96 96),(R u29 Z1509 29)⟩,⟨Z1947,Z3716,Z5526,Z1947⟩⟩,⟨⟨Z478,(R u113 Z2507 113),(R Z4531 u96 96),(R (R Z5790 u102 102) u103 103)⟩,⟨Z1304,Z2942,(R (R Z5124 u60 60) u78 78),Z1304⟩,⟨(R Z1627 u16 16),(R Z3261 u128 128),(R (R Z5407 u20 20) u84 84),(R Z1627 u16 16)⟩,⟨(R u8 Z2045 8),Z3875,(R (R Z5561 u103 103) u112 112),(R u8 Z2045 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z2110 109),Z3889,Z5576⟩,⟨(R u79 (R u76 Z543 76) 79),(R u113 Z2513 113),(R (R Z4544 u60 60) u96 96),(R (R Z5804 u60 60) u102 102)⟩,⟨Z1330,Z2976,(R (R (R Z5139 u78 78) u96 96) u102 102),Z1330⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u64 (R (R Z3286 u56 56) u60 60) 64),(R (R (R Z5416 u20 20) u60 60) u84 84),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u65 Z116 65),(R Z2238 u108 108),(R (R Z4266 u20 20) u84 84),Z5637⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2613 113),Z4651,(R Z5851 u60 60)⟩,⟨Z1411,Z3026,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1411⟩,⟨(R Z1814 u103 103),Z3536,(R Z5457 u96 96),(R Z1814 u103 103)⟩⟩,⟨⟨(R u8 Z263 8),(R u109 (R Z2328 u77 77) 109),(R Z4352 u112 112),(R (R Z5719 u96 96) u102 102)⟩,⟨(R u93 Z1076 93),(R u120 Z2762 120),(R Z4728 u60 60),Z6839⟩,⟨(R u93 Z1490 93),Z3049,(R (R (R Z5335 u20 20) u84 84) u112 112),(R u93 Z1490 93)⟩,⟨(R u44 Z1838 44),Z3639,(R (R Z5500 u60 60) u112 112),(R u44 Z1838 44)⟩⟩,⟨⟨(R u8 Z363 8),(R u45 Z2394 45),(R Z4495 u112 112),(R (R (R Z5744 u60 60) u96 96) u112 112)⟩,⟨Z1203,(R u120 Z2872 120),(R Z5101 u78 78),Z6977⟩,⟨(R u29 Z1554 29),Z3183,(R (R (R Z5372 u20 20) u84 84) u96 96),(R u29 Z1554 29)⟩,⟨Z1999,Z3738,(R (R Z5533 u96 96) u102 102),Z1999⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2161,(R (R Z4148 u78 78) u96 96),(R Z5585 u60 60)⟩,⟨(R u79 Z557 79),(R u49 Z2523 49),(R Z4552 u96 96),(R (R Z5814 u60 60) u102 102)⟩,⟨Z1356,Z2984,(R (R (R Z5143 u78 78) u96 96) u112 112),Z1356⟩,⟨Z1712,Z3359,Z5425,Z1712⟩⟩,⟨⟨(R u65 Z129 65),(R u44 Z2247 44),(R (R (R Z4294 u20 20) u84 84) u112 112),(R (R Z5658 u96 96) u112 112)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2652 u20 20) u60 60),Z4667,(R (R Z5867 u60 60) u112 112)⟩,⟨Z1443,Z3031,(R Z5177 u78 78),Z1443⟩,⟨Z1821,Z3575,(R Z5463 u96 96),Z1821⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R u45 Z2333 45),Z4395,(R (R Z5726 u96 96) u103 103)⟩,⟨Z1091,Z2787,(R (R (R Z5078 u20 20) u78 78) u84 84),Z6857⟩,⟨(R u29 Z1502 29),(R (R Z3099 u108 108) u128 128),(R (R (R Z5347 u20 20) u84 84) u112 112),(R u29 Z1502 29)⟩,⟨(R Z1869 u108 108),Z3680,(R Z5510 u96 96),(R Z1869 u108 108)⟩⟩,⟨⟨(R u8 Z372 8),(R u109 (R u79 Z2424 79) 109),(R (R Z4519 u96 96) u102 102),(R (R Z5758 u60 60) u102 102)⟩,⟨(R u120 Z1231 120),(R (R u120 Z2887 120) u128 128),(R (R Z5110 u78 78) u112 112),Z7742⟩,⟨(R u29 Z1568 29),(R Z3208 u128 128),(R (R (R (R Z5392 u20 20) u84 84) u103 103) u112 112),(R u29 Z1568 29)⟩,⟨Z2030,Z3773,(R (R Z5539 u60 60) u96 96),Z2030⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2189,(R (R Z4171 u78 78) u112 112),(R (R Z5603 u96 96) u112 112)⟩,⟨(R u80 (R u76 Z603 76) 80),(R u113 Z2555 113),Z4568,(R (R Z5823 u103 103) u112 112)⟩,⟨Z1368,Z2988,(R (R Z5148 u78 78) u102 102),Z1368⟩,⟨(R Z1759 u102 102),Z3451,(R Z5432 u96 96),(R Z1759 u102 102)⟩⟩,⟨⟨(R u76 Z176 76),(R u45 Z2312 45),(R (R Z4310 u20 20) u84 84),(R (R Z5682 u103 103) u112 112)⟩,⟨(R Z932 u84 84),(R u113 Z2708 113),Z4687,Z6571⟩,⟨(R u29 Z1476 29),Z3035,(R (R Z5186 u78 78) u112 112),(R u29 Z1476 29)⟩,⟨(R u44 Z1827 44),Z3613,(R (R Z5476 u102 102) u112 112),(R u44 Z1827 44)⟩⟩,⟨⟨(R u8 Z310 8),(R u45 Z2337 45),Z4419,(R Z5732 u96 96)⟩,⟨Z1144,(R u120 Z2817 120),(R Z5088 u78 78),Z6920⟩,⟨(R u29 Z1506 29),(R (R Z3104 u108 108) u128 128),(R (R (R Z5363 u20 20) u84 84) u96 96),(R u29 Z1506 29)⟩,⟨(R (R Z1920 u102 102) u103 103),Z3688,(R Z5521 u96 96),(R (R Z1920 u102 102) u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R u49 Z2497 49),(R Z4525 u96 96),Z5773⟩,⟨(R u93 Z1287 93),(R u113 Z2921 113),(R Z5120 u78 78),(R u93 Z1287 93)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z3258 u128 128),(R (R Z5402 u20 20) u84 84),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u8 Z2037 8),Z3854,Z5550,(R u8 Z2037 8)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2215,(R Z4187 u78 78),(R Z5624 u102 102)⟩,⟨(R Z694 u16 16),(R u49 Z2579 49),(R Z4627 u103 103),(R (R Z5835 u60 60) u103 103)⟩,⟨Z1402,Z2996,(R (R (R Z5160 u78 78) u102 102) u112 112),Z1402⟩,⟨Z1765,Z3456,(R Z5445 u102 102),Z1765⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z2316 109),Z4343,(R (R Z5714 u60 60) u96 96)⟩,⟨(R Z985 u84 84),Z2734,(R Z4707 u112 112),Z6723⟩,⟨(R u93 Z1484 93),Z3043,(R (R Z5313 u20 20) u84 84),(R u93 Z1484 93)⟩,⟨(R u44 Z1833 44),Z3617,(R Z5487 u103 103),(R u44 Z1833 44)⟩⟩,⟨⟨(R u8 Z356 8),(R u45 Z2383 45),Z4447,(R Z5737 u96 96)⟩,⟨Z1170,(R Z2839 u103 103),(R (R Z5094 u78 78) u103 103),Z6972⟩,⟨(R u29 Z1510 29),(R u109 (R u93 Z3147 93) 109),(R (R (R Z5367 u20 20) u84 84) u96 96),(R u29 Z1510 29)⟩,⟨Z1948,Z3719,(R Z5527 u112 112),Z1948⟩⟩,⟨⟨(R u76 Z501 76),(R u113 Z2508 113),(R Z4532 u96 96),(R (R (R Z5793 u60 60) u102 102) u103 103)⟩,⟨Z1307,Z2946,(R Z5126 u78 78),Z1307⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u64 Z3267 64),(R (R (R (R Z5409 u20 20) u60 60) u84 84) u112 112),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u8 Z2048 8),Z3879,(R (R Z5563 u60 60) u103 103),(R u8 Z2048 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z2115 109),Z3892,(R (R Z5578 u60 60) u112 112)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u113 Z2515 113),(R Z4547 u96 96),(R Z5806 u102 102)⟩,⟨Z1342,Z2978,(R (R (R Z5140 u78 78) u96 96) u103 103),Z1342⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3335,(R (R Z5417 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2239 u108 108),(R (R (R Z4270 u20 20) u84 84) u96 96),(R Z5650 u60 60)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2615 113),Z4652,(R Z5856 u112 112)⟩,⟨Z1413,Z3028,(R (R Z5171 u78 78) u103 103),Z1413⟩,⟨(R Z1817 u103 103),Z3538,(R Z5458 u96 96),(R Z1817 u103 103)⟩⟩,⟨⟨Z267,Z2329,Z4367,(R (R (R Z5722 u60 60) u96 96) u102 102)⟩,⟨(R u93 Z1077 93),(R u120 Z2771 120),Z4731,Z6840⟩,⟨(R u93 Z1493 93),Z3051,(R (R Z5338 u20 20) u84 84),(R u93 Z1493 93)⟩,⟨(R Z1865 u108 108),Z3671,(R Z5502 u112 112),(R Z1865 u108 108)⟩⟩,⟨⟨(R u8 Z365 8),(R u45 Z2396 45),Z4507,(R (R Z5750 u60 60) u96 96)⟩,⟨(R u8 Z1204 8),(R u120 Z2873 120),(R (R Z5104 u78 78) u96 96),Z6993⟩,⟨(R u29 Z1555 29),(R Z3205 u128 128),(R (R Z5381 u20 20) u84 84),(R u29 Z1555 29)⟩,⟨Z2001,Z3741,(R (R Z5534 u96 96) u103 103),Z2001⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2183 u108 108),(R Z4163 u78 78),Z5586⟩,⟨(R u80 (R u76 Z592 76) 80),(R u113 Z2550 113),Z4563,(R (R Z5815 u60 60) u102 102)⟩,⟨Z1357,Z2985,(R (R (R Z5145 u60 60) u78 78) u96 96),Z1357⟩,⟨Z1723,Z3392,(R Z5426 u112 112),Z1723⟩⟩,⟨⟨(R u65 Z130 65),(R u44 Z2253 44),(R (R (R Z4296 u20 20) u84 84) u112 112),Z5671⟩,⟨Z900,(R u120 Z2659 120),Z4671,(R Z5868 u112 112)⟩,⟨(R u76 Z1449 76),Z3032,(R (R Z5180 u60 60) u78 78),(R u76 Z1449 76)⟩,⟨Z1822,Z3589,Z5472,Z1822⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R u45 Z2334 45),(R Z4403 u112 112),(R (R (R Z5729 u60 60) u96 96) u103 103)⟩,⟨Z1116,Z2804,(R (R (R (R Z5083 u20 20) u78 78) u84 84) u112 112),Z6889⟩,⟨(R u29 Z1503 29),(R Z3100 u128 128),(R (R Z5350 u20 20) u84 84),(R u29 Z1503 29)⟩,⟨(R Z1870 u108 108),Z3682,Z5514,(R Z1870 u108 108)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R u64 (R u44 Z2441 44) 64),(R (R Z4520 u96 96) u102 102),(R Z5760 u102 102)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R u120 Z2888 120) u128 128),(R (R Z5112 u60 60) u78 78),Z7770⟩,⟨(R u93 Z1590 93),Z3209,(R (R (R Z5395 u20 20) u84 84) u103 103),(R u93 Z1590 93)⟩,⟨Z2031,Z3793,(R Z5540 u96 96),Z2031⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u44 Z2191 44),(R (R Z4172 u78 78) u112 112),(R (R Z5605 u60 60) u96 96)⟩,⟨(R u80 (R u76 Z608 76) 80),(R u113 Z2556 113),Z4584,(R (R Z5825 u60 60) u103 103)⟩,⟨Z1383,Z2989,(R Z5156 u78 78),Z1383⟩,⟨(R Z1760 u102 102),Z3452,Z5436,(R Z1760 u102 102)⟩⟩,⟨⟨(R u76 Z182 76),(R u109 Z2313 109),(R (R Z4311 u20 20) u84 84),(R Z5686 u103 103)⟩,⟨(R Z933 u84 84),(R u113 Z2719 113),Z4691,Z6579⟩,⟨(R u29 Z1477 29),Z3037,(R (R Z5190 u60 60) u78 78),(R u29 Z1477 29)⟩,⟨Z1828,Z3614,(R (R Z5478 u60 60) u102 102),Z1828⟩⟩,⟨⟨(R u79 Z343 79),(R u45 Z2338 45),(R Z4427 u96 96),(R (R Z5733 u96 96) u112 112)⟩,⟨Z1145,(R u120 Z2818 120),(R Z5090 u78 78),Z6947⟩,⟨(R u29 Z1507 29),(R u45 (R u29 Z3115 29) 45),(R (R (R (R Z5364 u20 20) u84 84) u96 96) u102 102),(R u29 Z1507 29)⟩,⟨Z1936,Z3707,(R Z5524 u103 103),Z1936⟩⟩,⟨⟨(R Z455 u77 77),(R u49 Z2505 49),(R Z4527 u96 96),(R Z5774 u112 112)⟩,⟨(R u93 Z1292 93),(R u113 Z2933 113),(R Z5121 u78 78),(R u93 Z1292 93)⟩,⟨(R u93 Z1594 93),(R Z3259 u128 128),(R (R (R Z5403 u20 20) u84 84) u112 112),(R u93 Z1594 93)⟩,⟨(R u8 Z2039 8),Z3861,(R (R Z5551 u102 102) u103 103),(R u8 Z2039 8)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2235,(R (R Z4254 u20 20) u84 84),(R Z5625 u103 103)⟩,⟨(R Z695 u16 16),(R u113 Z2602 113),(R (R Z4631 u103 103) u112 112),(R (R Z5836 u60 60) u103 103)⟩,⟨Z1407,Z2997,(R (R (R Z5162 u60 60) u78 78) u102 102),Z1407⟩,⟨Z1770,Z3458,(R Z5454 u96 96),Z1770⟩⟩,⟨⟨(R u65 Z233 65),(R u109 Z2318 109),Z4347,(R Z5716 u96 96)⟩,⟨Z1042,Z2744,(R Z4708 u112 112),Z6736⟩,⟨(R u93 Z1485 93),Z3044,(R (R (R Z5316 u20 20) u84 84) u96 96),(R u93 Z1485 93)⟩,⟨Z1834,Z3618,Z5493,Z1834⟩⟩,⟨⟨(R u8 Z357 8),(R u45 Z2384 45),(R Z4451 u112 112),(R (R Z5738 u96 96) u112 112)⟩,⟨Z1172,(R u120 Z2867 120),(R Z5096 u78 78),Z6973⟩,⟨(R u93 Z1531 93),(R u109 (R u93 Z3150 93) 109),(R (R (R (R Z5368 u20 20) u84 84) u96 96) u112 112),(R u93 Z1531 93)⟩,⟨Z1949,Z3733,(R Z5529 u60 60),Z1949⟩⟩,⟨⟨(R Z510 u78 78),(R u113 Z2509 113),(R (R Z4535 u96 96) u112 112),(R (R Z5795 u102 102) u103 103)⟩,⟨Z1309,Z2965,(R (R Z5129 u78 78) u102 102),Z1309⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u64 Z3268 64),(R (R (R Z5410 u20 20) u84 84) u112 112),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),Z3881,Z5571,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11797 ok11797)
