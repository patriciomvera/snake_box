import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2563551 : Store4 := (node (node (node (node (node (lf 155655) (lf 15637815465) (lf 14295916693) (lf 3457393)) (node (lf 6420178585566483398790) (lf 4094074931) (lf 133056209641634) (lf 131951999451166)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 134156727894226) (lf 133053792796736)) (node (lf 53330676293657) (lf 127008023109831) (lf 3162411) (lf 53330676293657))) (node (node (lf 11208302727) (lf 12685025453) (lf 53332287348821) (lf 95667175669776)) (node (lf 5570453523) (lf 1396146674501828646) (lf 128108608643239) (lf 16107044899)) (node (lf 102814874558611) (lf 12953559221) (lf 1693419988130267224) (lf 126458199326806)) (node (lf 123708011454617) (lf 15638012041) (lf 3375425) (lf 123708011454617))) (node (node (lf 2885804043) (lf 35737416622121) (lf 136903762043081) (lf 113259898847256)) (node (lf 30238650343447) (lf 35737953542169) (lf 136905372803273) (lf 102266795671606)) (node (lf 86322065875085) (lf 1433759) (lf 1999084) (lf 16644874360)) (node (lf 1417379) (lf 113813011087502) (lf 3359055) (lf 1417379))) (node (node (lf 25840603766799) (lf 132504104607889) (lf 1720474) (lf 133051376877596)) (node (lf 100615582834823) (lf 136902151184553) (lf 15906480301) (lf 117660227125306)) (node (lf 10671546511) (lf 1679561) (lf 3424537) (lf 10671546511)) (node (lf 127005875314855) (lf 14430150867) (lf 3440993) (lf 127005875314855)))) (node (node (node (lf 1335431) (lf 1400875) (lf 1761367) (lf 3342709)) (node (lf 720655664502898824) (lf 12416622771) (lf 1876195) (lf 12214255651)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 2007157) (lf 16241279043)) (node (lf 88521357598865) (lf 963883583378350214) (lf 3522863) (lf 88521357598865))) (node (node (lf 11208417415) (lf 15906218125) (lf 53332287348761) (lf 113259361976336)) (node (lf 10403111059) (lf 12416639155) (lf 1044962122311188646) (lf 100067235512366)) (node (lf 10671579283) (lf 12685058205) (lf 136905641238713) (lf 136353804124246)) (node (lf 8265006124671624773776) (lf 13758980235) (lf 3522881) (lf 8265006124671624773776))) (node (node (lf 10403045515) (lf 62126769446957) (lf 123709622493337) (lf 131951596797976)) (node (lf 47830836371475) (lf 66524816023577) (lf 9150666052579048063144) (lf 117659958689846)) (node (lf 103914386137229) (lf 1441187618913386528) (lf 3162371) (lf 136354877866086)) (node (lf 1876137) (lf 6510207053) (lf 3211601) (lf 1876137))) (node (node (lf 25840603750407) (lf 8855301943827497287824) (lf 53332555702301) (lf 95668115193886)) (node (lf 118209782145171) (lf 9150449853405433594024) (lf 132507057856689) (lf 126456320278586)) (node (lf 18144022470673) (lf 125358554317000) (lf 3440927) (lf 18144022470673)) (node (lf 6715398561535624495238) (lf 16309215443) (lf 3260771) (lf 6715398561535624495238)))) (node (node (node (lf 89070240874630) (lf 90068884532266470469812234) (lf 1540278906820018198) (lf 3449251)) (node (lf 792721505079361672) (lf 12416622741) (lf 1892455) (lf 12886237248)) (node (lf 17044376608779) (lf 11658617006051033448476) (lf 16443662549) (lf 126457662455886)) (node (lf 88521223381137) (lf 598087) (lf 3326259) (lf 88521223381137))) (node (node (lf 84122371432583) (lf 1360113478899417126) (lf 66526963769417) (lf 131951059927056)) (node (lf 14161240211) (lf 828762948696850582) (lf 66528037642343) (lf 117659421818926)) (node (lf 12550627467) (lf 1581239) (lf 136905573990584) (lf 15033253984)) (node (lf 811043) (lf 761933) (lf 3227973) (lf 811043))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 136904298930329) (lf 95667980976156)) (node (lf 47832447049751) (lf 136902151184567) (lf 7315742763) (lf 126456051843126)) (node (lf 846764701413228684) (lf 12953526449) (lf 3285391) (lf 133057014022256)) (node (lf 1026919682631073954) (lf 7583948817) (lf 3359063) (lf 1026919682631073954))) (node (node (lf 87420906365063) (lf 133602810945683) (lf 1585320401323098144) (lf 10603749406)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 16175136944) (lf 136351925076026)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 3178789) (lf 35736342749209)) (node (lf 3825541159) (lf 1089988771796639890) (lf 3424615) (lf 3825541159)))) (node (node (node (lf 2617434119) (lf 1417261) (lf 118761685926038) (lf 3277179)) (node (lf 1812127763) (lf 16443154581) (lf 1612345848116297766) (lf 15033172003)) (node (lf 10404224881745549475850) (lf 103916399599773) (lf 16443416757) (lf 136353267253326)) (node (lf 123705863938193) (lf 7047159881) (lf 3522871) (lf 123705863938193))) (node (node (lf 92919001391241) (lf 11879702695) (lf 119311441764505) (lf 95667712540696)) (node (lf 117108525703317) (lf 35737953558553) (lf 132506789404841) (lf 11677810734)) (node (lf 51129237069845) (lf 1532079) (lf 942139) (lf 868453)) (node (lf 1859747) (lf 1695823) (lf 3162439) (lf 1859747))) (node (node (lf 918828891648401546) (lf 132503030833297) (lf 9150562459341049888920) (lf 113260167282716)) (node (lf 118207768879251) (lf 106115288703129) (lf 13355929156955920744490) (lf 136351656640566)) (node (lf 1288047087694594070) (lf 581699) (lf 3449251) (lf 1288047087694594070)) (node (lf 88858040197222780681601030) (lf 7584096273) (lf 3539287) (lf 88858040197222780681601030))) (node (node (lf 113810124955787) (lf 6863008549520194945170) (lf 15101264032) (lf 10604027934)) (node (lf 119307817394327) (lf 3959840795) (lf 7852679219) (lf 123158187999296)) (node (lf 53330676293663) (lf 113812943986823) (lf 3309861) (lf 53330676293663)) (node (lf 12416524455) (lf 7852499029) (lf 3309929) (lf 12416524455))))) (node (node (node (node (lf 9518817198302440800262) (lf 15637881001) (lf 16443449557) (lf 3482023)) (node (lf 97316511015053) (lf 7852171315) (lf 827491) (lf 133051511095326)) (node (lf 7969714099905612644488) (lf 12550824091) (lf 134156727894194) (lf 136352327729216)) (node (lf 53330676293649) (lf 118211393151111) (lf 3359023) (lf 53330676293649))) (node (node (lf 10134610055) (lf 11879686285) (lf 66526426882133) (lf 100065222246416)) (node (lf 10134659219) (lf 1396146674501828630) (lf 127008828350631) (lf 16241279011)) (node (lf 10537361555) (lf 106115557073053) (lf 1693419988130267192) (lf 14362165334)) (node (lf 123708011454609) (lf 1044953874296258696) (lf 3440961) (lf 123708011454609))) (node (node (lf 2885902347) (lf 35737416622097) (lf 119311441666201) (lf 117657945423896)) (node (lf 47830836387863) (lf 66524816023605) (lf 136905372803241) (lf 105565330604086)) (node (lf 103914386186389) (lf 864793395251757214) (lf 16376496316) (lf 15435907174)) (node (lf 1482915) (lf 13893189774) (lf 3440975) (lf 1482915))) (node (node (lf 43432789811215) (lf 7084346957107568115856) (lf 1654938) (lf 136349911810076)) (node (lf 118207768879239) (lf 136902151184537) (lf 1080994217999302828) (lf 123157785346106)) (node (lf 720663361889681550) (lf 1745097) (lf 3522841) (lf 720663361889681550)) (node (lf 127004935774343) (lf 133605092925651) (lf 3490145) (lf 127004935774343)))) (node (node (node (lf 1204363) (lf 58827026571307) (lf 1540279456911474758) (lf 3252619)) (node (lf 792713258540826760) (lf 12685058227) (lf 1908965) (lf 12215148598)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 66528305913909) (lf 117661569302606)) (node (lf 123705863954585) (lf 1035941177416278150) (lf 3162419) (lf 123705863954585))) (node (node (lf 13355901063) (lf 8707709976289488486540) (lf 66526426882121) (lf 117657408552976)) (node (lf 12013723795) (lf 12416639143) (lf 127558852591782) (lf 102266258800686)) (node (lf 10671579275) (lf 12684992669) (lf 136905641107641) (lf 15033213024)) (node (lf 319523) (lf 13893197963) (lf 3547567) (lf 319523))) (node (node (lf 13624270987) (lf 35737416572945) (lf 136903762026649) (lf 133051108442136)) (node (lf 47832446984211) (lf 101717107974297) (lf 8855486620552901755048) (lf 123157516910646)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 3187075) (lf 16107044970)) (node (lf 1482925) (lf 6510207049) (lf 3162451) (lf 1482925))) (node (node (lf 43433863667727) (lf 1466419) (lf 1567303803253391388) (lf 100066161770526)) (node (lf 118208171532423) (lf 9150449853405433594008) (lf 16175169768) (lf 12483117114)) (node (lf 35736342749213) (lf 1630279) (lf 3473695) (lf 35736342749213)) (node (lf 8486285992611741450374) (lf 14430134419) (lf 3309923) (lf 8486285992611741450374)))) (node (node (node (lf 1105927) (lf 102815948431499) (lf 118211661586583) (lf 3539321)) (node (lf 1204243) (lf 16443187381) (lf 57731273482311) (lf 13825064995)) (node (lf 32437673631771) (lf 12953559227) (lf 16443662517) (lf 13825294414)) (node (lf 106113677893785) (lf 7047028807) (lf 3359031) (lf 106113677893785))) (node (node (lf 110510650499207) (lf 1360113478899417102) (lf 66526963769369) (lf 133050571571216)) (node (lf 14161436819) (lf 1515577) (lf 108807456308923179341512744) (lf 123156980039726)) (node (lf 6862900449933387776138) (lf 1581231) (lf 136904768684216) (lf 131956428636256)) (node (lf 1368227) (lf 15906480331) (lf 3260741) (lf 1368227))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 136903761928345) (lf 100066027552796)) (node (lf 47832446984199) (lf 101717107875993) (lf 7181459531) (lf 12214681654)) (node (lf 846764701413179532) (lf 12953460897) (lf 3293443) (lf 136355548954736)) (node (lf 1368103) (lf 6510190609) (lf 3424599) (lf 1368103))) (node (node (lf 96216999387271) (lf 133603213631667) (lf 1843416) (lf 113260301500446)) (node (lf 84628054252200188107210760) (lf 4094124083) (lf 132506990739632) (lf 12885450816)) (node (lf 53328528793625) (lf 98531217821732469624815622) (lf 3195173) (lf 53328528793625)) (node (lf 7046832169) (lf 6241820755) (lf 3457383) (lf 7046832169)))) (node (node (node (lf 4764917767) (lf 4094009387) (lf 118761685827734) (lf 3383707)) (node (lf 5570224147) (lf 9002857885867424759956) (lf 1612345848116068390) (lf 15033720928)) (node (lf 87421711769747) (lf 12685107373) (lf 9150688575524852891828) (lf 123159664394326)) (node (lf 123708011454621) (lf 14564270279) (lf 3244349) (lf 123708011454621))) (node (node (lf 110512261243017) (lf 792729753094504590) (lf 123709622509769) (lf 100065759117336)) (node (lf 954862087519248530) (lf 66524816023607) (lf 136904835915977) (lf 131953073193006)) (node (lf 51131384569877) (lf 1532063) (lf 876603) (lf 1876074)) (node (lf 434211) (lf 5302181903) (lf 3211591) (lf 434211))) (node (node (lf 918828892453707914) (lf 106114751733905) (lf 9150593986187708924056) (lf 117658213859356)) (node (lf 87421443301511) (lf 136902151184565) (lf 1941613) (lf 105565599039546)) (node (lf 1288047087694594062) (lf 680003) (lf 3482023) (lf 1288047087694594062)) (node (lf 88859811084653856798556166) (lf 12396716463577138528272) (lf 3244381) (lf 88859811084653856798556166))) (node (node (lf 113810124955783) (lf 8929043885775664726162) (lf 1859683) (lf 15369224222)) (node (lf 101715094446217) (lf 3959775259) (lf 134706483716307) (lf 12885729344)) (node (lf 35736342732825) (lf 127008023060679) (lf 3326245) (lf 35736342732825)) (node (lf 15637749927) (lf 7852433429) (lf 3539307) (lf 15637749927))))) (node (node (node (node (lf 1138823) (lf 15637749897) (lf 14564368533) (lf 3539313)) (node (lf 97316510998665) (lf 4094107701) (lf 860261) (lf 136350046027806)) (node (lf 7969822190145161576596) (lf 846779546229620890) (lf 134156727763122) (lf 14362001475)) (node (lf 88521357631641) (lf 127007486173319) (lf 3457327) (lf 88521357631641))) (node (node (lf 11208351879) (lf 15906250925) (lf 53332287348809) (lf 102264245534736)) (node (lf 10403094675) (lf 1396146674501730326) (lf 127558852821190) (lf 16241680498)) (node (lf 10537361547) (lf 12953559213) (lf 1693419988130136120) (lf 131955757547606)) (node (lf 7084274890716363292816) (lf 1663051) (lf 3473729) (lf 7084274890716363292816))) (node (node (lf 9597722763) (lf 62126769446959) (lf 136903762043033) (lf 123155503644696)) (node (lf 47832447000599) (lf 35737953443865) (lf 132506789159081) (lf 12214362166)) (node (lf 103914386186381) (lf 1581121) (lf 1999036) (lf 131956831289446)) (node (lf 1417385) (lf 13893157006) (lf 3457359) (lf 1417385))) (node (node (lf 43433863553039) (lf 8855301943827497320616) (lf 14094516378) (lf 10603487262)) (node (lf 118209782161559) (lf 136901614182553) (lf 1974385) (lf 12483076154)) (node (lf 1318945) (lf 1745101) (lf 3244315) (lf 1318945)) (node (lf 127005875364007) (lf 16309199059) (lf 3514795) (lf 127005875364007)))) (node (node (node (lf 1335435) (lf 58827831894059) (lf 1540279456911474710) (lf 3375481)) (node (lf 792721505079378060) (lf 16443154611) (lf 1941733) (lf 12482723875)) (node (lf 1269787) (lf 35738221977629) (lf 13724904574675183108148) (lf 123159127523406)) (node (lf 123705863954577) (lf 1035945575462789254) (lf 3277107) (lf 123705863954577))) (node (node (lf 13356032135) (lf 1433647) (lf 66526426882073) (lf 123154966773776)) (node (lf 14161207443) (lf 12282388647) (lf 127008761233574) (lf 105564793733166)) (node (lf 12550660251) (lf 7084401006900703232156) (lf 136905574121688) (lf 15369764960)) (node (lf 352291) (lf 113263389532298) (lf 3178821) (lf 352291))) (node (node (lf 13624369291) (lf 62126769446953) (lf 136904298930377) (lf 136349643374616)) (node (lf 30238650327047) (lf 136901614297269) (lf 9150634525732254580904) (lf 12214640694)) (node (lf 720662262378037388) (lf 12953559225) (lf 3195139) (lf 16241279082)) (node (lf 1876141) (lf 7584096335) (lf 3277139) (lf 1876141))) (node (node (lf 87420906365067) (lf 92487031319405306755432466) (lf 1843297) (lf 102265185058846)) (node (lf 118209782145159) (lf 9150449853405433495704) (lf 132506990739632) (lf 131953878499386)) (node (lf 53328528793629) (lf 56630687948871) (lf 3490079) (lf 53328528793629)) (node (lf 1384489) (lf 133605092909203) (lf 3342691) (lf 1384489)))) (node (node (node (lf 1006706695) (lf 783720904639398026) (lf 118761685926086) (lf 3187075)) (node (lf 1812111379) (lf 12685058197) (lf 57731273252903) (lf 14362001443)) (node (lf 32437673615379) (lf 103916399665309) (lf 16712114389) (lf 131955220676686)) (node (lf 123705863938201) (lf 4899528713) (lf 3424567) (lf 123705863938201))) (node (node (lf 92919001325703) (lf 1360113478899384334) (lf 123709622509781) (lf 136349106503696)) (node (lf 86321931657363) (lf 35737953558581) (lf 136905372803303) (lf 15369355310)) (node (lf 1286173) (lf 1581215) (lf 1121530463204868280) (lf 133055940280416)) (node (lf 1400995) (lf 13758980237) (lf 3293509) (lf 1400995))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 9150593986187843240136) (lf 102265050841116)) (node (lf 87421443301523) (lf 136901614297257) (lf 7181459499) (lf 131953610063926)) (node (lf 1302559) (lf 106115557171377) (lf 3326211) (lf 136355683172466)) (node (lf 30239724216359) (lf 7584096329) (lf 3473751) (lf 30239724216359))) (node (node (lf 113809185431687) (lf 133602945163411) (lf 15101264032) (lf 117658348077086)) (node (lf 84122774184073) (lf 4094124075) (lf 1990771) (lf 113262583201856)) (node (lf 35736342749201) (lf 118211393167559) (lf 3227941) (lf 35736342749201)) (node (lf 7046897705) (lf 7852433491) (lf 3539303) (lf 7046897705)))) (node (node (node (lf 9597689991) (lf 4094042157) (lf 118211594469526) (lf 85771570872336)) (node (lf 3422773267) (lf 1499191) (lf 1612345298024710182) (lf 868387)) (node (lf 87421711769739) (lf 12685107357) (lf 2039929) (lf 14362124374)) (node (lf 106113677861009) (lf 15638012103) (lf 3277117) (lf 106113677861009))) (node (node (lf 1138699) (lf 1450033) (lf 136904298930391) (lf 102264782405656)) (node (lf 1237015) (lf 66524279136297) (lf 136904835915945) (lf 133052584837166)) (node (lf 88521223397525) (lf 1499311) (lf 207815348928570) (lf 16241279077)) (node (lf 10773348927599370633250) (lf 1504245711217672206) (lf 3293511) (lf 10773348927599370633250))) (node (node (lf 1171471) (lf 132504104607913) (lf 14161633435) (lf 123155772080156)) (node (lf 100615985504407) (lf 136901614280857) (lf 16175177933) (lf 12482797626)) (node (lf 1288047087694561294) (lf 811075) (lf 3514795) (lf 1288047087694561294)) (node (lf 127005338443943) (lf 1728595) (lf 3318163) (lf 127005338443943))) (node (node (lf 113811198697607) (lf 8929061900174174208146) (lf 106994141370980030466244642) (lf 126454441230366)) (node (lf 119307280490633) (lf 12685107379) (lf 134706483716275) (lf 15369502784)) (node (lf 35736342732817) (lf 118210990497927) (lf 3211559) (lf 35736342732817)) (node (lf 12416589993) (lf 14564368595) (lf 3285391) (lf 12416589993))))) (node (node (node (node (lf 1204359) (lf 8560118009301034123400) (lf 16443416725) (lf 3309941)) (node (lf 6493974569610265067656) (lf 7852236853) (lf 958565) (lf 11678277678)) (node (lf 7969822186296669536392) (lf 1548349) (lf 133605831098546) (lf 868419)) (node (lf 123705863954589) (lf 127008023044231) (lf 3506479) (lf 123705863954589))) (node (node (lf 13355835527) (lf 15906349229) (lf 66526963769431) (lf 105562780467216)) (node (lf 14161191059) (lf 1396146124410372118) (lf 127558852821158) (lf 16644333688)) (node (lf 12550643867) (lf 12953559197) (lf 1693419987324829752) (lf 133055269191766)) (node (lf 8265006124671624773784) (lf 13893214411) (lf 3506497) (lf 8265006124671624773784))) (node (node (lf 13624254603) (lf 62125695688721) (lf 136904298930389) (lf 10201415704)) (node (lf 30238650327059) (lf 66524816023593) (lf 136904835670185) (lf 113261912113206)) (node (lf 103914654638229) (lf 1441187618913452064) (lf 1933500) (lf 133056342933606)) (node (lf 1482921) (lf 113813011087502) (lf 3539279) (lf 1482921))) (node (node (lf 25840603750411) (lf 8855301943827497320592) (lf 53332555767837) (lf 10940039198)) (node (lf 118208171532435) (lf 7084382990303170461848) (lf 1657386792527921200) (lf 15369453626)) (node (lf 18144022470681) (lf 1876181) (lf 3359007) (lf 18144022470681)) (node (lf 127005875298439) (lf 14295916691) (lf 3539297) (lf 127005875298439)))) (node (node (node (lf 1335443) (lf 58827026554891) (lf 1540279456911376406) (lf 3424633)) (node (lf 792721505079378056) (lf 12685090997) (lf 2007269) (lf 12483584058)) (node (lf 17044376608787) (lf 35738221912093) (lf 16712114419) (lf 13825253454)) (node (lf 123708011454623) (lf 1646665) (lf 3309875) (lf 123708011454623))) (node (node (lf 7305658333200028598407) (lf 26941189316623) (lf 66526963769429) (lf 9664544784)) (node (lf 12013756563) (lf 12282290327) (lf 1908841) (lf 113261375242286)) (node (lf 12550627475) (lf 1581243) (lf 136905574121656) (lf 126458870415456)) (node (lf 417827) (lf 1679437) (lf 3195205) (lf 417827))) (node (node (lf 13624500363) (lf 62126769446929) (lf 123709622395033) (lf 86871887822876)) (node (lf 47830836371463) (lf 106115288719513) (lf 9150666052578913616040) (lf 15369420854)) (node (lf 846764701413228692) (lf 12953559217) (lf 3227907) (lf 16643981418)) (node (lf 1876149) (lf 6510206993) (lf 3342675) (lf 1876149))) (node (node (lf 113809185431691) (lf 133602945179827) (lf 6510321697) (lf 105563719991326)) (node (lf 7896026205551422750854) (lf 9150449853405299277976) (lf 16175169712) (lf 133053390143546)) (node (lf 18144022437905) (lf 98530627489893313900199942) (lf 3522847) (lf 18144022437905)) (node (lf 3288670247) (lf 16309182611) (lf 3359079) (lf 3288670247)))) (node (node (node (lf 4764852231) (lf 837765199679471754) (lf 972895731106496662) (lf 3219847)) (node (lf 3422724115) (lf 16443220149) (lf 1612345848116297798) (lf 14362632278)) (node (lf 32437673615371) (lf 12685107381) (lf 16712114357) (lf 133054732320846)) (node (lf 106113677893777) (lf 860233) (lf 3506487) (lf 106113677893777))) (node (node (lf 110511187370119) (lf 1360112928808026126) (lf 136903762043093) (lf 86871619387416)) (node (lf 99516339658901) (lf 35737953558569) (lf 132506789404873) (lf 126455514972206)) (node (lf 33537051025429) (lf 1532087) (lf 942187) (lf 136354475212896)) (node (lf 1466531) (lf 15906480269) (lf 3342661) (lf 1466531))) (node (node (lf 918820095555379338) (lf 132504104607917) (lf 8265118743802991411352) (lf 105563585773596)) (node (lf 100615582834835) (lf 136901614297241) (lf 7181262891) (lf 133053121708086)) (node (lf 17044242358287) (lf 869298094524989600) (lf 3350935) (lf 17044242358287)) (node (lf 56628540203047) (lf 6510157841) (lf 3490135) (lf 56628540203047))) (node (node (lf 113810124972175) (lf 133603213598867) (lf 1843360) (lf 123155906297886)) (node (lf 101715094462613) (lf 4094124059) (lf 7852679251) (lf 117660629778496)) (node (lf 53328528793617) (lf 127007486189767) (lf 3260709) (lf 53328528793617)) (node (lf 11879653543) (lf 7852466261) (lf 3211625) (lf 11879653543)))) (node (node (node (lf 10134560903) (lf 15906218155) (lf 1777753) (lf 86871082516496)) (node (lf 5570256915) (lf 31339772698647) (lf 128108608643271) (lf 1335402)) (node (lf 10671595675) (lf 106115557138589) (lf 66527500640313) (lf 15369683030)) (node (lf 123705863905425) (lf 15638143177) (lf 3350935) (lf 123705863905425))) (node (node (lf 1812062219) (lf 35737416622125) (lf 123709622509721) (lf 105563317338136)) (node (lf 17044108140563) (lf 66524279136281) (lf 128108608430249) (lf 136351119769646)) (node (lf 103914654638235) (lf 1499295) (lf 16443613373) (lf 16242221170)) (node (lf 1384611) (lf 13893189830) (lf 3342663) (lf 1384611))) (node (node (lf 17043571204103) (lf 132503030800529) (lf 1720522) (lf 10469851164)) (node (lf 118208171548823) (lf 106115288604825) (lf 16175177901) (lf 113262180548666)) (node (lf 10805829787) (lf 11953940565911115726914) (lf 3547567) (lf 10805829787)) (node (lf 100616656707719) (lf 12470512450370236071954) (lf 3375457) (lf 100616656707719))) (node (node (lf 113811198828687) (lf 8929061901273685835922) (lf 126459139874978) (lf 10604068894)) (node (lf 119309428072601) (lf 12685107355) (lf 134706483585203) (lf 12885770304)) (node (lf 53330676293661) (lf 127007083520135) (lf 3309863) (lf 53330676293661)) (node (lf 11879653513) (lf 16443416787) (lf 3441009) (lf 11879653513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab23abc3e90829 0x189a127c247049e 0x93e1278621048a 0x159a2f7c61b0bdd) (w 0x1d662d085678c36 0x12c439b475b82b2 0x186c2d0475d8e5e 0x16a62af85a88ebf)) (q (w 0x15742d347618696 0x183a3b1c56d0696 0x1d9e2d187658c22 0x17fa3b4c34b0a46) (w 0xf122ffc60f0c22 0x157c309476b8046 0xda23b6c56f0a4a 0x186c2c144438886))) (q (q (w 0x1dc62b3860c8edf 0x1dce30786110bc1 0x14923bac4b10a41 0x17ca307c5590c1e) (w 0x1d7c2c145f38ab6 0x1d7e1c083be8b07 0xf0a3bbc1fb099d 0xeac23180498092)) (q (w 0x15be2af856e8ef3 0x18d23bdc1d70461 0x1df63a9873707b2 0xd2a3bfc0250789) (w 0x180c2b54781848a 0xdac1e247838b0a 0x38c20d478580ba 0x5e40ba862c8f0f)))) (q (q (q (w 0x6dc13b80108c5b 0x162e30a858a84ef 0x56a3c4c2bb0541 0xbdc11b878b8f06) (w 0x3040ae478d85ea 0xa2413c478f82e6 0x7960f284a68513 0x14123c8c4450a65)) (q (w 0x1d640ae47938a1e 0xccc33447958692 0x1a5c0084797866a 0x1e6e16981008f33) (w 0x169c2f1c5e50bc5 0x171630185c48bcb 0x422acc5590b29 0x1a6c00845958d22))) (q (q (w 0x1a3e34780108c07 0x110a348c3a708c5 0x156c2c244398872 0x16162d282350887) (w 0x14922c9c61b0b25 0x164c2d0469b8ece 0x165a3cfc2a50f3b 0x15b415287a18aba)) (q (w 0x123424785408f47 0x174e30885d28f4b 0x1ea620787a78ad2 0x18342e8c61b0ba1) (w 0x1eb62ac85688f57 0x1622345c68b0021 0x174c2e1455f8abe 0x1b2415d87288b13))))) (q (q (q (q (w 0x109c36c45c38dee 0x15b23d7c6cb0d92 0x1114298455d8aba 0x1be415d87368adb) (w 0x15442c647b18d96 0x7422a8c57704da 0xd7a34bc71f0d2e 0x155c2bd47b38b5a)) (q (w 0x143c2984557837a 0x122424785028af7 0x104e20983c68f6b 0x126a2f2c5e50691) (w 0x143c281449b8a3e 0x1ede2c283488a3f 0xf122e0c61b0b81 0x143c296461b8702))) (q (q (w 0x1eee2e2856a8f73 0x12aa3dec4dd09dd 0x7760ee87bf8972 0xf141df804b0101) (w 0x1f0e1d5845e8f83 0x423b1c76302b9 0x1e0c0ae47c58d0e 0x6cc0f547c7846a)) (q (w 0x7dc0fd84f083d7 0x122c247852e8f93 0x1f361cf84f08f97 0x1afa2adc55b0c01) (w 0xf12300c6b1084e 0x12bc27847cf870a 0xbb40e382ea8fa3 0xbb6121834a85d7)))) (q (q (q (w 0xf123e9c7d10a45 0xe0c01747d58706 0x1f661f083688faf 0x1f6e07580e70021) (w 0xc2b886150a91 0x82c10787dd837a 0x1f7e2198524841f 0xd223f0c4050175)) (q (w 0xa3f1c2330b06 0xd1a2a4c54b0a92 0xaec326454b860e 0xaec35647e58572) (w 0x4b423047e78d52 0x1fae15f85248fd3 0xd2a3efc2bf0fbd 0xf6438a47ed8576))) (q (q (w 0x1fc628485408fdf 0x1fce0fb81ff0fad 0x14243fac3070a89 0x1fe615d866e8fef) (w 0x146a3fdc375077d 0x1e7415147fd8806 0x4bc23047ff868e 0x151c14b85409003)) (q (w 0x20161ff83f09007 0xf12403c25b010d 0x8f4278480986ee 0x172e30a85ca9017) (w 0x1fc3e245ad8b5a 0x90c318407f80f6 0x11ca127c24f0d76 0xafc381480d87fa)))))) (q (q (q (q (q (w 0x17c630885f0901f 0x1332408c39b0831 0x133627584ef0402 0x10d621a843b06d1) (w 0x11da409c3830839 0x11341b44815830e 0xbbe0e282ee902f 0x99a40cc42d0a49)) (q (w 0xf02133c269038a 0x7f41734269874e 0x14c410184ca9037 0x6fc00844cb8a5a) (w 0x11ee23d8502837f 0x150240ec3070a8d 0x122423f481f8806 0x17962f2847088ff))) (q (q (w 0x11823c3c4390f0d 0x10a4238482187ca 0x14b410185309047 0x2046408841c904b) (w 0x13e42a8c5510379 0x1e9c20648278506 0xfa422f482982b2 0x2bc18081329057)) (q (w 0x20be0618158905b 0x15020d1c1a308ed 0xeb2418c545044e 0x20ce230845f009a) (w 0x20d615187ad02b9 0x20de14684ff0a35 0x148234dc69b068d 0xda241cc4af0a12)))) (q (q (q (w 0x1f42224c44f0892 0xd2c29387d1847a 0x111c40b483b8592 0x20f61c0841c902f) (w 0x20fe1e280250f81 0x1882024c04d0091 0xf34359484187b2 0x211613585049087)) (q (w 0x175e15187a10bad 0x149415185091089 0x1eb63d682a28f43 0x1e9c0ae484582b2) (w 0xf3435d4847881a 0x3443d481589093 0x78425c84a69097 0x213e0b98638909b))) (q (q (w 0x1aca2dbc5b706bd 0x1e5c356485188e6 0x2156201847290a7 0x166242bc33b0cd1) (w 0x20ec35645998b56 0x1054015841890b3 0xf0c01383be90b7 0x217e068866890bb)) (q (w 0x11da430c5110a01 0x107c239486382ca 0xefc42e838c90cb 0x219e21e8472871b) (w 0x562434c3b308bd 0xf44310486b81a2 0x16d42ee860690db 0x125a437c35f0a1a))))) (q (q (q (q (w 0x7e429948718962 0xd7a439c4bd094e 0xb41c445b18b62 0x12b243ac4a5094e) (w 0x1ddc2564877870a 0x12d42964777894a 0xe143bf84ac90f3 0xafc0d0863890f7)) (q (w 0x150243ec6a90fce 0x213c334487f8a1e 0x443ed80d9109f 0x30c31c46878d0e) (w 0x16d62da835e8fb7 0x214a440c7e7068d 0xd7a429c1730302 0xa8a2d6c3df0b5a))) (q (q (w 0x2204356488381a2 0x221628885409103 0x1052443c0d10d51 0x12d427548898702) (w 0x2236164869a9117 0x9f223fc1b908fd 0x6cc0f4427d836e 0x146e247851a83d3)) (q (w 0x9ea240c1b90901 0x6d410a427b836e 0x9fe0db827e842b 0x85a13cc1b704f1) (w 0x12342714217836a 0x132624584c889c7 0xa22267c48b099d 0xd141274289836e)))) (q (q (q (w 0x1e603c807e849f 0x20da03fc48f0ff9 0x121425947fd891e 0x1436243850c8967) (w 0x8421b9c35906e5 0x6bc1364211835a 0x7660d581d884db 0x76a1efc35b07bd)) (q (w 0xd641b841db8356 0xdbe1ac836e86e3 0x209a0d8c1b108f9 0x6b4107447d890e) (w 0x154e2a98002841f 0xa2aac5550005 0x153c001454d8a9a 0x153e2b881bc8007))) (q (q (w 0x6f22b8c5730379 0x15dc0de45738aea 0x6f62bc81bc8aeb 0xd7a2bbc5af06bd) (w 0x186429e435f8b66 0x158630885608a7b 0x16e22b1c5ab0ac5 0x18542c045798c2a)) (q (w 0x153630b854c8b03 0x15da2b8c6170ae1 0x182c00145778c2e 0x15ce30585728007) (w 0x17a22d5c60b0b61 0x17f42ba45af8bfa 0xd7e2fe835e8aeb 0x154a2d8c5dd0b79))))))) (q (q (q (q (q (q (w 0x17742da45538bba 0x16462cf85908b67 0x422aac59f0aa9 0x70c00841b38366) (w 0x6e60dc80108387 0x420dac1b50021 0x70400841b7836e 0x167e33380108383)) (q (w 0x422dac6a50021 0x1a7c00845b98d4e 0x2600481d08023 0x742006c00d03a1) (w 0xd740d8400f801e 0x122424041b18906 0xd761ff87fc83a3 0x16ca23ec1af08f9))) (q (q (w 0x1402211c42b0846 0xda442a848188fe 0x1ad41b4880d0d6a 0x3400481b68907) (w 0x163e2a9858e8b7b 0x62c356888d0c71 0xc0409f8133031e 0x2bc35f8547060e)) (q (w 0x59428085090a0e 0x11dc239841f0a1e 0x140422f83a90766 0x118a0c7c47f08c2) (w 0x175c20645dd8752 0x11640c5866901a2 0x11dc239887d083e 0xd9413582730d52)))) (q (q (q (w 0xfa435883dd0906 0x1eac20645d78d7e 0x21f406885e98a4a 0x62c33483370d52) (w 0x11dc239841f08b2 0x11fc2eb85030a12 0xfa435883dd06ca 0x175e35f8483031e)) (q (w 0x1aaa1c6c3a70719 0x1ae42eb85fd8a76 0x1ab418985448baf 0x17642cc82a30572) (w 0x9cc35480c5081a 0x143c281860b84d6 0x114431c853b0d56 0x1ac42eb8473083e))) (q (q (w 0x1ae40c783dd07d2 0x6f20c7c48308fe 0x1eec0ad44238846 0x56c3344483877a) (w 0x18461dc88328baf 0x11dc19f813f0265 0x2bc2a2828b04f2 0x141423087c30606)) (q (w 0xda442a86110d5e 0x89c27146118d6a 0x184230ac5410a8a 0x184635a8369101a) (w 0x57406780c90aa9 0x185e0c6886c819f 0x149a0ccc19908ed 0x199e1a586198ece))))) (q (q (q (q (w 0x13bc275823d095e 0x1a961a984ee8d3f 0x3400780090f89 0x9ac1ee85048d4f) (w 0x1ff61e886ae8ecf 0x11ea406c83909d5 0xc4c2a3447b84d6 0x1e5c1988886904f)) (q (w 0xf4435286ba906f 0x117c1d383b30d5e 0x684310845907d2 0x11cc23b83650346) (w 0x1a961d985468347 0x151c25c822104c5 0x20e626e84eb09de 0xf0c42e81310101))) (q (q (w 0x1aac3fe83a70d22 0x188441c86bb0a76 0x1ae422c818b033e 0x11cc23b8365031e) (w 0x1f12040c6110346 0x1a6a0c7c0e901da 0x15042a38509060e 0x18e422f82c90766)) (q (w 0x1ab4040843f07d2 0x11cc0b2841f0346 0x20635f861108ee 0x20a20d1c3dd08c1) (w 0x4b42fe47fd8186 0x43435c87fd0cd2 0x107c228863902ca 0x118c23b847307ba)))) (q (q (q (w 0x1ac443f83b308be 0x206308808110ce 0x1072308c3ef00f1 0x3142f44855870e) (w 0xb6c17086a68bd3 0x314206486d8d6a 0x17a615f85e8910f 0x10b4061816f108d)) (q (w 0xd1c3fb852482df 0x16a4423c60d0fef 0x12ca446c5d90ba2 0x1f122fbc5710bee) (w 0x13dc307488f8096 0x183e41787fd0ad2 0x1184054804d0f89 0x224620c885b08be))) (q (q (w 0x1174024885d0f89 0x225629b86b89127 0x159c3b285a11075 0x4a43e2483b8ad2) (w 0x145430a48978256 0x226e08684609133 0x22761d2810d08c5 0x227e1ee83a508bd)) (q (w 0x107214bc2970a35 0xa5c2a348a1804e 0x1ad435342978a82 0x228e26e85408d4f) (w 0x229627782210a8d 0xa5a453c85308e1 0x60431c48a9903e 0xdec25b84a49157)))))) (q (q (q (q (q (w 0x22be11e834a915b 0x22c628883e30a01 0xf7a459c5130a05 0x26e205840f0136) (w 0x11ae2d585db08d5 0x16ae1c380e30839 0x213a2edc3b50111 0x1a1e34380eb01c6)) (q (w 0x2242427c0ed10a9 0xabc255485587d2 0xabe1bd84b71022 0x1af2448c03d0a91) (w 0xe7425346bd912a 0xbfc2a34895895a 0x117c41983b3116b 0x14ec35583b908c2))) (q (q (w 0x5e444648b78d72 0x103419786ad0fce 0x1aa419d866901a2 0x180435886bf066e) (w 0xf7435c853b0d56 0x14ec35c48b7916e 0x85245dc6ab1173 0x22fe10f88bd809e)) (q (w 0x11fc28383010a8d 0x116c071841d070e 0x20cc1b083650766 0x22e4355812f0f8a) (w 0x2154230845f009a 0x11b41dc86bd07d2 0x3643e24301916e 0x2c41f840d981c6)))) (q (q (q (w 0x66c23b48b788c6 0x230619786ac9173 0x230e18084770d65 0x214214bc4dd052d) (w 0xeb423148518602 0xfc400580b1118b 0x1f6c20648c79066 0x2ea3edc41f089e)) (q (w 0x28e084810b0146 0x182a464c31b0d4d 0x2162305c3dd09fe 0xeb402783050626) (w 0x174423185a90c1a 0x1ff43ed810d0bb2 0xf74305833b0cd2 0x1ae429d86ab1066))) (q (q (w 0x10ec22786b10c72 0x1afc1dc8473083e 0x1acc35e808106c2 0x216646181650602) (w 0xc4c43e888d0d59 0xeb40278305066e 0x1ff4305810d08c6 0xd8441983dd0fb6)) (q (w 0x10ec358841f02ca 0x1aac040844f0c72 0x185c33486b90a76 0xee442c86bb10a2) (w 0xc0435986bd0d7e 0xb40f4404f9186 0xaac180c4a7094a 0xaae25388730a66))))) (q (q (q (q (w 0x10de220843706d1 0x21d2305c4bb0949 0xda230bc4a50736 0x21aa3edc4530896) (w 0x21661ee88519136 0x1182439c8b708bd 0x12d415548758246 0x230e26e8848916f)) (q (w 0x232e28b83170a89 0x22a466c12f0f89 0x12bc25248cf80b6 0x234e0fe84f091a3) (w 0x42246ac32b0a8d 0x22ac35648d78072 0x18e406286a89157 0x212246cc2d505ca))) (q (q (w 0xcac3534849896a 0xfbc28348db8652 0xc940bf86ac91bb 0xa3c46d86a70ca2) (w 0x2386060815891bf 0x21fc1f48869086d 0xa8c068885691c7 0xacc13582730d52)) (q (w 0xa8c3b3840c91cb 0xd1c2d085930ba2 0xb5431c86a90302 0x1a9c35682e511b2) (w 0x14bc159828f10da 0x151418382271092 0x143c20f86b310fe 0x13c35e88e30d62)))) (q (q (q (w 0x230c43f47678d6a 0x2394297839f06d2 0x17642cc853b0d56 0x140c1ee83fd0816) (w 0x1adc23f836d0a02 0x1ae447186b10ece 0x1af435a841f0a1e 0x22aa3b3c6b3009e)) (q (w 0x2126353886d05ba 0x150a42bc17910ad 0xa3c464486d89be 0xda426e887e9157) (w 0x1404464c3e51187 0x12d426088d988fe 0x14b435a88430d76 0x13c35e87670a1e))) (q (q (w 0x20422684728ecf 0x13e02786bd0ece 0x1d9e02e80790bad 0x175a421c3a710e5) (w 0xf74232810d112e 0x21741b5805d0816 0x106a2ebc3bf0786 0x132a44bc3830ed6)) (q (w 0xda2472c3630a2a 0x1bc3e248e787fe 0x10a445348e980ea 0x221e2148886914f) (w 0x210a44cc89906d1 0x223c1e2484386ca 0x1d7e1c0875f112e 0x33a447c15d0cd1)))))))) (q (q (q (q (q (q (q (w 0xdc2067c15b0222 0x6e206840b0036 0xe043af80ad0835 0x584447475f9112) (w 0x106a0b0c05d017a 0x36431c46878d0e 0x36620f84330836 0x11c2444c0b11125)) (q (w 0x10e434347738ee6 0x1ad41df83a70756 0x155a343c8530c72 0x572126c249049a) (w 0x215c460488f81a2 0x1d7c22286389127 0x5841e2475f90a6 0x1d7c1f48381107a))) (q (q (w 0x225e2f3856f0d66 0x11fc460c3e90a01 0x143c02786af112e 0x22244bc6bd0d7e) (w 0xfb42a188e90452 0x140442488df0742 0x14c429688250996 0x1d7c310844508fe)) (q (w 0x59442983d90c72 0x1abc35a889708e2 0x1afc28786bb009e 0xf121d0c6b30d7a) (w 0x1e140ae44cb80ba 0x19a4068875f881e 0x1aac19b833b0d52 0x179c2b786b90a76)))) (q (q (q (w 0x13c35785df0ba2 0x14ec44986aa8f0b 0x1e1635c87851093 0x1ac43c2884908e1) (w 0xe8635986b90742 0x1abc0c783ab1055 0x1f9c3d0418f809e 0x1d9429d86ab065e)) (q (w 0x1aa42f385e10b32 0x1e1434384708f0b 0xfa441e80bd031e 0xe8435983810d72) (w 0x1a1e02786af0d7a 0x1ec354885f0f09 0x13c357827704e6 0x14243f385248f0b))) (q (q (w 0x1d943c28505066e 0x14ec355832f0bc2 0xfbc47488408f43 0x175c1e283ab0f42) (w 0x215c2e885e70ade 0x14ec355832f0d5a 0x13c35786b90bbe 0x1e8625784aa8baf)) (q (w 0xf743e188cd08c1 0x175c1b583850816 0x177c2e8853b0d56 0x175e02786af0d72) (w 0x19a40b688750ca1 0x1946474807707de 0x1414420c0af08c1 0xda43e2851107ca))))) (q (q (q (q (w 0xe141bb83ab074e 0x188432883c50786 0x1ac42eb847107b2 0x13c35786b50d0e) (w 0x1af41d086bb0d66 0x1dd428484808baf 0x1adc35d85e10eca 0x21541d384388903)) (q (w 0x18e431086510786 0x1204238885307b2 0x1abc1f486bb0d6a 0x23a43104651809e) (w 0x102c1b583d9078a 0x12042e883dd07de 0x1aec02786af0bbe 0x1a1e44988ba8903))) (q (q (w 0x1944358848108e2 0x1af435983a10bae 0xfb407484188743 0x1aac455854487db) (w 0x107c41285310a76 0x1afc35e850f0742 0x215430044818d72 0xe8420f84810a3a)) (q (w 0x1ab21d0c6bd0d66 0x8f4183834f0bca 0x137442984ef0a86 0x1ad422284370c72) (w 0x1d842f34481883e 0xd4442988a70d5a 0x14bc11e86390566 0x175e26087cd08a6)))) (q (q (q (w 0x1a9c25a88d30a5d 0x140426f828b08fe 0xff440f85450a0a 0x143c35a88a306d2) (w 0x143c24086b10bae 0x143c35a88d88903 0x143c29684c110f2 0x8842a144818902)) (q (w 0x1acc24086be8baf 0x1152240c3a10d7a 0x1152328c36106ca 0x20dc3af46b7873e) (w 0xfa420e47618f2e 0x11c42f3856f02c2 0xf141df804b01b2 0xda23cbc04f0d5e))) (q (q (w 0x133426e847f1162 0x1abc35a87970702 0x228a266c51d009e 0x147430084dd101a) (w 0x43405787668f2f 0xf141f284610a0a 0x203635a83690a22 0x13c411e87f50691)) (q (w 0xf74280847f093e 0x1444406836b0816 0x1d84356879706d2 0x1ac402786af0d6a) (w 0x17442f3856f0b52 0x11c42f087650bbe 0x1a1c28e84cd0c02 0x5841f48810899b)))))) (q (q (q (q (q (w 0x36423885e70ade 0xdd41e283bf0096 0x36602786af099a 0x1f1428982710a09) (w 0x137c3e480250d4e 0x58625b84eb0956 0x11fc28387850bf9 0xf141df804b02c2)) (q (w 0x9c635c804f0d5e 0x1aa43c2c3370bf9 0x103403c866901a2 0x1ae413883dd07de) (w 0x11c42ef85d1078a 0x1ac428e8601099a 0x1e602786af01b2 0x8f41a587850fcd))) (q (q (w 0x1e41ce84f10d72 0x15bc2e887610d5a 0x11c42f385df0b52 0x147406c86b10c02) (w 0x1a1c02786af099a 0x1af435983a10902 0xc1c189888080f3 0x15bc2e8875e81b3)) (q (w 0x1182138c6130c1a 0x79c43b43a187ce 0x12061f7887487cf 0x13360f383850955) (w 0xe1425b877f0955 0xe9c1f287c506d2 0x1ad423184610756 0x2c4054883c8d0f)))) (q (q (q (w 0xa5e1b282968d5b 0x12f43afc2e50a65 0x182e1bb860a8ec3 0x1d9c0ad81290cd1) (w 0x1dda3b3c05d021a 0x1dac3e2477789f6 0x1ab61c0883d0d5a 0x1aa40ac87710fbd)) (q (w 0x3ac05e818f0cd2 0x2bc1ba87c5083a 0x1404283845b0a12 0x18e4356847f1162) (w 0x1afc1d3810d0872 0x238c22f87c308c2 0x1acc35a885507d2 0x63e02786af0d7a))) (q (q (w 0x138c348888910d1 0x1ab62a08545044e 0xe9c348888908bd 0x118409785fc8ed7) (w 0xf6431088e907de 0x1dac1b48377078a 0x1af435c86b30d6a 0x1ab4288804f0d5e)) (q (w 0x13c35786bd0d76 0xe140f387be8c43 0xa2c3e282790d4e 0x118428282ff015e) (w 0x222434343858f86 0x151426f838507de 0x13ec0b043858a82 0xefc1e284a50756))))) (q (q (q (q (w 0x1dac1b48377096e 0x18841c285110d6a 0x58635e804f0d5e 0x1ae428182fd0bf9) (w 0x58435e847f0a8a 0x9c6068827082c3 0x14921c2c7850d71 0xcec3f3866904e2)) (q (w 0x1aa429d86ab065e 0x1ae402786af070a 0x1afc284818f0d62 0x58635e81610a1e) (w 0xcb2138c3790789 0xb7417188ab044e 0x14c431c854511b6 0x10a4287887f104a))) (q (q (w 0x584358841f0c02 0x11bc35986bd031e 0x52a03cc6b300f2 0x10f44394161863e) (w 0xb8e2848544831f 0x1d942d0852501b2 0x19a206cc5690ace 0x1d9c0ae84610c22)) (q (w 0x1aa443e80c501b2 0x11dc0b2841f066e 0x113421d86b10d7e 0xf1402e844f0c72) (w 0x11cc35e80810736 0x17f402786af00f2 0x804267404f8d72 0xed402c4079873e)))) (q (q (q (w 0xa405681b280b3 0x3661c1841a8103 0x1b1a1c2c3d90c45 0x46c34543b5879a) (w 0x1b541e686ca8237 0x10ee1e686d4877f 0x1b1a237c2c90db1 0x11741e344cf87a2)) (q (w 0xed61da86d4878f 0x1b5208dc11d0235 0x160c119411d870a 0x45408b85548bfb) (w 0x8fc12081bc8c03 0x3c006868a8c23 0x692310c0090d9e 0xff428046398892))) (q (q (w 0x11dc36546698806 0x1a9e1a0866a8d0f 0x1aae23180b108bd 0x1882356c3290a89) (w 0x4840a746218d9e 0x12c43334121863a 0x8942a34667848a 0xb7c31042218442)) (q (w 0xddc1b446af85b2 0xf0235ac6910d67 0xd2a35cc38300ea 0xe6c1c546bb8f3e) (w 0xe2e1f5841d0832 0x141a35ec3e90a0d 0x1afe1f48501051a 0x141a3b3c21b0fb9))))))) (q (q (q (q (q (q (w 0x1afe1f486bf04f2 0x7a235dc2b90d75 0x7ee25284ad03f6 0x12aa3b5c07b0f9d) (w 0x104c2324771873e 0x11961bd83688827 0x153a3c2c7cb0e81 0xeac20945818b02)) (q (w 0x160e2c182308827 0xda23cbc11f08c5 0x344206479f9042 0x19bc0bb86268f7f) (w 0xefc36347c58df2 0x1f9e0608762877f 0x16d2406c0d11069 0x204639f800d0012))) (q (q (w 0x1b9c00680090d1d 0x20861e78624903f 0x1b7a40fc00f103d 0xf4430f4837879a) (w 0x1dce3b98524907b 0x189437183cf0dbd 0x1fbe1e787ee9093 0x22318c3cd0c61)) (q (w 0x13ca429c2db05c2 0xf3c31745298a52 0x215e27886d490ab 0x40242fc50f0a85) (w 0xd43f0c1090fc2 0xe4047487581b6 0x1fbc318862890ef 0x1bc03a859e8c53)))) (q (q (q (w 0x1fbe25884e68c63 0x134099487d848a 0x145c18b85429103 0x224e26188d29113) (w 0x151244bc3cf0c3d 0x145c2988517051e 0x19b429d867e914f 0x22c609384609157)) (q (w 0x2182420c0b31081 0x9bc45948bb87ca 0x17a621685e89167 0x2336378842d0c79) (w 0x236636c842d0c75 0x236e213842d0c89 0x236c32684290e6d 0x1c6c21986428c9b))) (q (q (w 0x191a326c64d0e52 0x13c239bc7310852 0x59c47048db8986 0x34007801082cf) (w 0xb8416d873b10a6 0x215e1e6885690a7 0x18b430f81830ced 0x97412b86208c3f)) (q (w 0x237e023805a8c5b 0x472470c5390dad 0x476316862104aa 0x1b5408e825b0709) (w 0x96c310411d8c5a 0x474343438584aa 0x2dc085411d86a6 0x151428988e086a7))))) (q (q (q (q (w 0x47419786c1069e 0x146628c8368823b 0xd4a316c11f02a1 0x1a2a1a9c7db05ba) (w 0x11da06ac0d501b6 0x11c02c418d831a 0x476198811c80b3 0x1f12357c2cf0d5d)) (q (w 0x1dc318461f8c3e 0x35606e80d48c63 0x239206ec00f0b79 0x71c43a436786ce) (w 0xd4e0e783528b7b 0x63a1c6c3610719 0x1c2de418f888e 0x1f16373881e8b7b))) (q (q (w 0x4ca40fc0231141 0x12aa43ac005000e 0x17743cf48a18056 0x238603d82708bbb) (w 0x13ba472c32d0a89 0xedc02d48e989be 0x23ae26f8546876f 0x6e202bc0570455)) (q (w 0x1224004800d001e 0x23b600781b28457 0x11ca2cec5750b39 0x236436448ef902e) (w 0x23c6258852291b3 0x1552479c3e910b5 0x118a47ac111021e 0x1eac3ba48f7824e)))) (q (q (q (w 0x23e625c84f08f57 0x14ba47dc36d0ce5 0xb6c11548fd85c2 0x8aa47ec52f11fa) (w 0x42166c2cd05aa 0x1cec007800d0012 0x3c00481b491ff 0x240612e88da836b)) (q (w 0x151428a87bd06d1 0x14743c284f10982 0x150c274852e9207 0x12d418044e99206) (w 0x204429b88fe8603 0x123c2878517001e 0x240c12b890109d2 0xc4c29c87c489d3))) (q (q (w 0x8ac06e851f1022 0xc9428e8785001e 0x13aa3c2c4e90642 0x13ca480c48b091a) (w 0x13a4261852f0a7e 0x14ba274c78504ba 0xcbc3e247858a1e 0xb6c26f88ff0a76)) (q (w 0x214a481c4e905c2 0x214e28f88110a6e 0xb6c170822b036e 0xa24429490589d2) (w 0x8ac16882f110a7 0x241e27482db05c2 0x1b9c484c3130a85 0x2414004848f120e)))))) (q (q (q (q (q (w 0x240c27482e105b6 0x123c48488528dcf 0xb4448186e7001a 0x13a416d82e10456) (w 0x122c1aa84ec85a3 0xb8448182d1001e 0x123c2a184e905b6 0xb6c48182d1001e)) (q (w 0x15a168c4e905c2 0x14dc3754057842e 0x30432142178a72 0x14a42a142db81a2) (w 0xb44192825709d2 0x2430142d19206 0x1b221aac00d001e 0xb6e16d863b0186))) (q (q (w 0x20421aac72d06a9 0x75c3e3448b801e 0x14a61f4846089d3 0xdb429cc06b0779) (w 0x1b9e06882a48a87 0x1e2424c850908f5 0x1d942ac85f10a46 0x1266122834888f7)) (q (w 0x204615c8171068d 0x1d8a429c06b0f8d 0x1822481c24300c2 0x72c17745918b22) (w 0x2416030867485df 0x8c411a80410421 0x8461f788008083 0x14ba483c0750f9d)))) (q (q (q (w 0x11442984909896a 0x24360ca84769217 0x1c6c31581990cb5 0x243e0bc817502d6) (w 0x1522488c4b709e1 0x14ec3914913819a 0x245e2248472922b 0x11da48ac9150dc1)) (q (w 0x219434d4919833e 0x4ce02481329237 0x14d617284c30a69 0x151248ec45108e5) (w 0x1512145c28b051a 0x31c489428d8a1e 0x247e26e83689227 0x154a47ec4bd11f9))) (q (q (w 0x19d2490c06900ce 0xfbc13c492385b6 0x1e0c11945018a02 0x97c12c8696924b) (w 0x202e405834a924f 0x148c29383f70a19 0x237613a88dc87ef 0x194a494c05302a5)) (q (w 0x163c136492b8576 0x1fb612187ec8b1f 0xe00185650231 0x4660ae8783046d) (w 0x2760d7809d0b1d 0xd2a2b2c3d30b6d 0x21aa125c2b70496 0xc422c7c0d10f5a))))) (q (q (q (q (w 0x1843ca459d8b3a 0x184615a86108f07 0x1e0a3d6c3cd0e95 0x1541b447838486) (w 0x1f94237863a925b 0x1f94407863e88df 0xb6c0628636901f 0x1ac0ae492f8812)) (q (w 0x6d2499c0c31263 0xb7429841b5801a 0x1a447a42dd8a2e 0xe41728106926b) (w 0xc6c18b8354926f 0x1c4c29b871686ab 0x122a49cc3cd0e2f 0x1943f1448b8e7e))) (q (q (w 0xaec311493b8486 0x14dc39d493d8c6a 0x29420380ba8e77 0x11a423385b6814b) (w 0x121c2428520927f 0xd2c3ce86e69283 0x14c044494382f2 0x251e0298150928b)) (q (w 0x2526028806f0111 0x2424a5c039010d 0xcac4a3494d81f6 0x254605b8100929f) (w 0xca605b8329029d 0x235a1b9c39106e5 0x18441a348d785a6 0x254e01c81008c23)))) (q (q (q (w 0x1bb24aac5370d05 0x79c0dc4957879a 0xc5434b495988fe 0x198e4958662862b) (w 0x24ae36382bb0e31 0x195a4adc9570dbd 0x14ec47f495d82da 0x1d324b0c7c512bf)) (q (w 0x85e10b86ef0a76 0x1c9c377c5370e45 0x215429d882092c7 0x1b7c29d87129043) (w 0x1bc2410c82110ab 0x23c637486ed11e2 0x21543d6853b12ad 0xc94190822a8f5b))) (q (q (w 0xc94190896092cb 0x1bc429d874e864b 0x12d625a847e92cf 0x25a6360853b0da5) (w 0x836376820d0e95 0x25ae36f806b0cd9 0x25b60bc81730c7d 0x25be0bc81810c6d)) (q (w 0x19fa4b8c36d0e89 0x41ef495592aa 0x65c12a835692e7 0x25de18f848a92eb) (w 0xc844b280dd0a3d 0xc86287828d1062 0x15ec33484c708ad 0x14ec37644578f0a))))))))) (q (q (q (q (q (q (q (q (w 0x1d0a4b2c74b0cd3 0x25d24bcc6e90a76 0x128c20e49758646 0x25f6261820692f7) (w 0x116a4bfc06f0789 0x3b40dc498186ca 0xecc231498381d2 0x3400488ec930b)) (q (w 0x10741cd845a91db 0x65c0a749878832 0xb601681ea832f 0x262631e853b0c8d) (w 0x41a3c5c78b0465 0xf1431444018802 0x1cde39b87228c53 0xeda4c5c12b0a51))) (q (q (w 0xa6405243b78452 0xa6614e892e814b 0x1e0a192c3130649 0x5d4481478382ea) (w 0x24be28886149207 0x14620dac21f0369 0x87e0e78545052e 0x21b228cc8fb0cf9)) (q (w 0x2334370467d8a12 0x263618f835691f7 0x263e391842d0c8d 0x17fe3f785ff0ee9) (w 0x1b8637084270dc5 0x1d4c39284270e65 0x1fbe41b86e28eeb 0x14ec38983cd0e61)))) (q (q (q (w 0x1b8437847ef8fde 0x259c29d898e8dc3 0x14ec398483791f6 0xd5a4c8c6e311f7) (w 0x25bc337499384b6 0x1bc209496f92da 0xdd4348836880df 0x1cee39d873e8827)) (q (w 0x1fba2c1c5830691 0x16a43c047ef88da 0x1b6c29d86fe932b 0xcdc4ccc331132f) (w 0x2d40c881009337 0x7040e1895e933b 0x141a4afc68f037e 0x85c13a83ef08fe))) (q (q (w 0x109c20c8914933f 0x257433749a1883e 0x268e1ee845e92bb 0x25924d2c53b0c5d) (w 0xf8c28249a7866e 0x1bfc29b870087c7 0x5fc0bc864e9353 0x5e42cf495d92ba)) (q (w 0x6a408149ab8b2a 0x192c01c808a935b 0x14dc32549af8c66 0x14dc3a149b18c8e) (w 0xcdc10b49b38e8e 0x150c19f88aa936b 0xdb420585d50b8a 0xe9402783ab10aa))))) (q (q (q (q (w 0xf741f4891508c6 0x25824dbc33712f2 0x26dc4dcc1c1037e 0x11841f48915084e) (w 0x26d44598337133e 0x141a4cfc33d08fe 0x102a058c0af0162 0x56c2b485d31346)) (q (w 0x13409588ab00d6 0x12442a836d021a 0x2454213895f12f2 0x1264cf8337009e) (w 0x268e0db804d08bd 0x2c402483e90d7a 0xcf44cf89b508fe 0x49409189aa8093))) (q (q (w 0xcc419f895d133e 0x5e437e40498092 0x20c447241238cf6 0x267e1d3881691cb) (w 0xf8a4d5c3a710b9 0x4c423143e38a22 0x26ee1d4845e936f 0x26f61b283b310e5)) (q (w 0x26da1c5c0e90715 0x9142c249bf8752 0xfac40049c18f02 0x26ee4dd88329387) (w 0x26da4e2c3a70869 0x271423949b78756 0x248e14c8922938b 0x1f2411c802103d1)))) (q (q (q (w 0x12dc27884ab0746 0x8e626483a283d3 0x271e1b283e51065 0x6e24e4c33b1229) (w 0x1d5a4e5c47f0ed6 0xb9c3e5446588ca 0x11d2173c1cf0392 0x203c36144758316)) (q (w 0x9c011841a901f 0x5d40b5861c939b 0x1cc40bc86fe82eb 0x2424e7c67f0c3b) (w 0x1d6a4e8c03904b6 0x1e1a3adc8110182 0x5ac33b49d386fa 0x25764ae86f90cba))) (q (q (w 0x1f124eac7a302b1 0x11ea4ebc25904be 0x3dc0a5447b8576 0x1e8e3d1893093b3) (w 0x75c23d49db8182 0x277611e891088f7 0x277e36581790cd5 0x1d0c32381d713b5)) (q (w 0x219c39a467f8cfe 0x276e19e804e8e87 0x230a4f0c3350d05 0x248c33548c38f4a) (w 0x1e9c208492385b6 0x9c00e83a28f4f 0x1b242748720803b 0x241431544e98cea)))))) (q (q (q (q (q (w 0x278e031815c920b 0x13a4f2c3cd0e69 0x1d640ad49e78682 0x27a61d983688eb3) (w 0x21a06cc0ed01b1 0x130447341a7834e 0x572260c5330a62 0x239e0308531924a)) (q (w 0x10c00c81f10ecd 0x56c11a82330132 0xa142b7855f02ba 0x64021855483e3) (w 0x56c11a82330132 0x1ac2b3876f1262 0x10e26f848a8033 0x16a41a581f10691))) (q (q (w 0x3c404a815883e3 0xcec10b4095817e 0x122a05fc1790d06 0xc8c18f8145100e) (w 0x2fc19a87008ecf 0x25d412d848a900f 0x3d407b80b7010e 0x3d616c848a810f)) (q (w 0x136c25585ff0e8d 0x9fc14d85091152 0x1d5420f8079024e 0x122c16c83530216) (w 0x8f4130825b0ea2 0x50402a80530ece 0xb7c07a40798cc2 0x14c03c835701eb)))) (q (q (q (w 0x7c01587670112 0x16d401180e10052 0x192c38080a9024a 0x122a00fc6610c66) (w 0x3d41ab831f10ee 0xc7c0cb402980a6 0xa412d848b016e 0x252a014c66100a6)) (q (w 0xc8c18f848b04b6 0x198401480870296 0x3d419383568053 0x122c05b816080f3) (w 0x1e603c808304b6 0x14c19189d912e9 0x198400f802900f2 0x5dc0b6864b0c66))) (q (q (w 0x594403868302e6 0x52a00fc0bf0e02 0x14c1918975129a 0x2744245402984aa) (w 0x25da03cc029016e 0x1e4080814b0072 0x122a03cc02901ea 0x3d405b81491326)) (q (w 0x2144c6848a810f 0x1e404381010072 0x18cc330802901ea 0xcd4341817702da) (w 0x7c05f870102ca 0xd5c04281008053 0x54a03cc1450282 0xc8c042c975129a))))) (q (q (q (q (w 0x122a043c25500a6 0x3d418f814312a6 0x122c05b815281ef 0x1e407b835704b6) (w 0x18cc330808701ea 0x1c040b2817702da 0x2784014801f017e 0x278200fc0bf0e02)) (q (w 0x1c0400f864b02e6 0x3f4048401f817e 0x1cd2014c055029a 0x7e0b2801f08ee) (w 0x1fda03cc33b0d05 0x15a42b387650b42 0x2fe2d08846810f 0x9b207ac32f0e01))) (q (q (w 0x118207bc50d0b22 0x15141fe821705fe 0x20ec41740fd8806 0x26d436b4143885a) (w 0x52e2e8840c8293 0xf0c0458047076d 0x7600e8270808f 0x203a045c92302b1)) (q (w 0x4fc196415388de 0x5860b88932827f 0x118c1ee810d1051 0x13a0cbc3b310d2) (w 0xce402741e583ca 0xa6e26e883284ff 0x1714208889f0779 0x3442b4856b0ba6)))) (q (q (q (w 0x434241431f911e 0xc8e22f8461074a 0x122a1a9c4df11a9 0x145c47f846f8a6e) (w 0x14cc29684df1126 0x11ba28bc7b909d6 0x8ac06e88ff0a3e 0x130c48084df08df)) (q (w 0x2404237452d8a2e 0x14b445285170986 0x14dc008446f914e 0x5c435d45178b6a) (w 0x244c0ac452d8182 0x1d6a299c16b00ce 0x24140ad459182e2 0xcbc37b45ff8cea))) (q (q (w 0x245419d86748cc3 0xcbc48a46bb921e 0x1aee35d86f70e8f 0x1e6a3adc1fd011d) (w 0x24523b3c03501c2 0xa4c174479b824e 0xc6418a452b8a56 0xa0410e859c862b)) (q (w 0x1d8c2b385a1068e 0xacc05e815d106a 0x1a5438e810b0206 0x4d417886c90d76) (w 0x245419786f703da 0x24218cc05d0cea 0x6fc084805103fa 0xe418c80b501de))))))) (q (q (q (q (q (q (w 0xe8c49647f78322 0x7f41018091100f 0x1fdc01180270212 0x64438f83190172) (w 0x642db40278072 0xd2c29285a107f2 0xa43ed87290b86 0xf341e48725124e)) (q (w 0x179c30984710796 0x1c1434a871d03e2 0x1c6c0c886bb0e3e 0xcbc37b81c70332) (w 0xa620f879b122a 0xe7c08080b908a9 0xe40c884f10406 0xc64172897c8633))) (q (q (w 0xa411e82450e4a 0x8c01286b10e16 0xe40cc807300ea 0x17448a832f0dee) (w 0x6fc05a8120804b 0x24540c8804500e7 0x24433a8027004a 0x532090c0390322)) (q (w 0x1c2c4a481bf016a 0x94404186b10052 0x9c0128121047a 0x1e6c01c819100ba) (w 0x241c03940258cea 0x1ca42e186670e42 0x1c2c02880550fb6 0x1aec38f83cd0112)))) (q (q (q (w 0xe40cc871b0322 0x9448a832f0dee 0x222013c2510d62 0x2d4077802b100e) (w 0x9c08581090172 0x64438f81fd0402 0x64404780250072 0x23a013c0250072)) (q (w 0x6440138725124e 0x9e0128039038e 0xe40c8875b0215 0xa6013841f004a) (w 0xda4015c02b0745 0x14402a8109037e 0x23c04481fd0402 0x107c01480b9016a))) (q (q (w 0x64438f8025004e 0x251a012c9c90072 0x1e6c48a8025062a 0x2dc0a740278322) (w 0x9418a80270d2e 0x960c8879b122a 0x159c2d086110f29 0xc6c34b402782ba)) (q (w 0x1e0403585fc8053 0xdcc1de4073848a 0x24c426b85bf019a 0x91403580730032) (w 0x168400cc5c10ace 0x91429640738f02 0x2d63ed857a8107 0x2de24e83d506dd))))) (q (q (q (q (w 0x16ec39180ef89aa 0x8c415280c70a9a 0x16843b785930bde 0x1aec38286950f02) (w 0x1ac034806703ae 0x6c405b410b848a 0x160c2d0820b0bde 0x6f42dd830f0932)) (q (w 0x1ac490854d0bd6 0x2de122806900ce 0xa9c135847f0a3d 0x31c0ac85690ab2) (w 0x1bbc39380b7021e 0x42c2e182b7056a 0x20c32180250cb6 0x1c1434a871d0dee))) (q (q (w 0x1b240eb84910d76 0x1ac44e48675120a 0x241205bc915065e 0x170c33341218676) (w 0x11e420f84510e52 0x19d40418643033e 0xcbc37b81210676 0x1aec48a80b70e36)) (q (w 0x2de35886c903ae 0x56c090c1111225 0x1c1434a867509d2 0x153c19d86c90d76) (w 0x1574012865b061e 0xadc15a85870c86 0x270411a87b70572 0x1c7448a86f7048a)))) (q (q (q (w 0x75c24886bb0d2a 0xcbc012c6b10d92 0x27020a6c0b7122a 0x92c18781bd056a) (w 0x1a5438e86f70f6e 0x8d43b785a10d76 0x4442a9832f048e 0x2643828695122a)) (q (w 0x8d42c3855d0bfe 0x2dc27480cd03ae 0x1ac40a6862b048e 0x19d436486bb0922) (w 0xf64486871a8133 0x13a449180990cb6 0x18ac12384910d76 0xcec05b86b1029a))) (q (q (w 0x2d44914099922a 0x1aec4e087c70b86 0x9144e486750e3e 0x2de35887470dee) (w 0x170c15c80b50c85 0x53637b871f0d92 0x1e7c27383770f41 0x8cc385810d09a2)) (q (w 0x159c3b7801902b6 0x74c0a687810b42 0x1c8438f86c9016e 0x1c740f886050132) (w 0x1a5438289c90cea 0x1ac435d86f7048a 0x1a4205bc7230e8e 0x640ad870b021a)))))) (q (q (q (q (q (w 0x1a543c085a10ace 0xa200cc6bb0e0a 0x1e1414688cb097a 0x1c8c05b80190b86) (w 0x26439086c9122a 0x1ac437b89c90cea 0xe9c35940198e8e 0x24ba014c3c3078a)) (q (w 0x1ac385802906ca 0x139438f801900ba 0x19d404c87210d62 0x1d8a00cc9631392) (w 0x1aec32189230572 0x11ca04cc6750d92 0xf6438d847701fe 0x6412289050132))) (q (q (w 0x245419d862b0d62 0xf0c4cf8472816f 0xbac498805d0e16 0x1c7c35d89230132) (w 0x91448c8675068a 0xacc3c085a10ace 0x2dc35d86b10032 0x8443cc40ff9392)) (q (w 0x1c2c483877912c6 0x3fc48a871b079a 0x42c012414d816e 0x6415983450d92) (w 0x53439040198d62 0x19d407f871b0032 0x245433080b71392 0x961c686148033)))) (q (q (q (w 0x6648a83390031 0x1da205bc1f30bed 0x13bc275823d095e 0x43409685fe81ff) (w 0x33447a410b8d76 0x3fa0a6c15b02ba 0x53e28486bb0a7e 0x202a07fc6bb01fd)) (q (w 0x130c3c2420b8d76 0x6439282b30b86 0x3fa118c74712c6 0x217c28487290b86) (w 0x1c9418d84df10da 0x1d1c37b89630032 0xc0c2304247922a 0x22f423142eb89fe))) (q (q (w 0x249c2784303860a 0x159c17583030216 0xda4262820b0b42 0x1ca42e180ff09ba) (w 0x144c28785110d2e 0x64392871f0a12 0x1ac43a386f712c6 0x151412389150672)) (q (w 0x13b43e6891e81ff 0x1ee428281fd07fa 0x42e28784c30f0a 0x4040d488a30891) (w 0xfbc1f280bb020e 0x24144818099017a 0x8f449381ff0c56 0x1c7c28288d309e2))))) (q (q (q (q (w 0x19d44b180190e4a 0xbf419c86b10676 0xc5c34b8231063a 0x1bdc07f8247122a) (w 0x11ec39040998e8e 0x53c04c84af0972 0xd1c2d1810b0e52 0xc5c17e86970462)) (q (w 0x1ac412380ff060e 0x1aec3a386f70672 0x64392871f0d92 0x56a00cc91512c6) (w 0x6b42c0409980ba 0xd2c3bd8041056e 0x13dc04d404183ae 0x3fe2e7840b07ea))) (q (q (w 0x42e1e983d70f65 0x53e22f888108c1 0x82e37882bb0db5 0x7060e081bf04c9) (w 0x1b5c341801f111d 0x1d5415d87808463 0x1be2123c6d70e02 0x8a42a3431592da)) (q (w 0x34430d87268633 0xaec260875486df 0x1f8a1b9c73f0566 0xd221c6c78b05ee) (w 0xbd417d83cb8eb2 0x16a1ebc06b071a 0xe40478091008a 0xfd612283d6808b)))) (q (q (q (w 0x41a23cc32f042d 0x29c083447b806e 0xb943c883f1015a 0xd8c1b0803b0fb6) (w 0xae43f340ad898e 0x1e5414f87b689ab 0x30415c82a4853f 0x1842c282ec89cb)) (q (w 0xfac0df44e78486 0x13a60ce809087d7 0x13b606887a7111d 0x191433b81710629) (w 0x1eec29c431592de 0x48c39644f79262 0x1e040ac86808247 0x9fa2c0c5a90ade))) (q (q (w 0x314207458580d6 0xb43bf45c18852 0xf74414402d83d6 0x16040ac866e83d7) (w 0x139407a45818ade 0x170e0ae85690ab2 0x21aa2e7c08702cd 0xce410b45eb810e)) (q (w 0x17f6145827a8bef 0x17fe1b487cd08e5 0xa5c2ff80fd08e5 0x109c2f545ff8e76) (w 0x3f422d45eb8576 0x204c42d80e30f9a 0x4342da85eb0032 0x118440088330f86)))))))) (q (q (q (q (q (q (q (w 0x1cd43aa801f0dae 0xcec4aa82970bfe 0x85c19789a9136a 0x2f40eb85c281fb) (w 0x106c4d989b100d6 0xdf445689d30e2e 0x1f340e188050ff6 0x146c097813108ba)) (q (w 0xd741ff830306d2 0x7442a288eb01fa 0x7c36b804f0e76 0x26d419d8955052e) (w 0x26ba07ec2170bee 0x56c02d805d00c2 0x85c08681310b22 0x11a02dc5f7009e))) (q (q (w 0x18cc27784f1040a 0x16d2023c05d00c2 0x270c1f084130f0e 0x8c43c780190c96) (w 0xcec36b83ab008e 0x26ba023c46308c2 0x1ac025878f079e 0x237c0238717075a)) (q (w 0x16842b3805b08c6 0x26a424582bb068e 0xc4c18b831b063a 0xcec4aa80fd060e) (w 0x13c10b873b052e 0x7c4da86d70bee 0x11e2ff87350eaa 0x232c2a3804311b6)))) (q (q (q (w 0x122a021c217008e 0x232c021831b11b6 0x26a2021c217008e 0xcdc23c86d709aa) (w 0x1ac023c01f042e 0x17dc021823d009e 0x10c11e804680b7 0xddc180821e808f)) (q (w 0x1b5c29681d71366 0x26a42458317066e 0x98412c825f078a 0x11c02e80610c66) (w 0x85c0e8805b0e2e 0x17dc021823d009e 0x258c0eb8942808f 0xaec1bb83751366))) (q (q (w 0x17dc0278755043e 0x11ba02dc217062e 0xcdc36b805b0fb6 0xf0c4d4848b074e) (w 0x96412f8735078a 0x1c5c319891904c2 0x1cec02e806b00c2 0x10c11e804f042e)) (q (w 0x16e023864b0bee 0x11bc3ed84451085 0x26ca07ec73b0e2e 0x75c26181c3894e) (w 0xc6c3db848b03a6 0x13744448547060e 0x7c027821703a2 0x16c2fb8043047a))))) (q (q (q (q (w 0xd2a10fc2d11352 0x642d0841906e6 0x8d405e80d10ede 0x22dc4d981d710a6) (w 0x26a407e821f0fb6 0x13c39d81d105a2 0x17dc021823d003e 0x1b5c02d80470c96)) (q (w 0x22b43ec8418843f 0x8d421c81d71366 0x2f4068876f0032 0xaec1a587630b42) (w 0x7c027873b03a2 0x192c2fb8043047a 0x1d5436b805b008e 0xa5c10b80f5043e))) (q (q (w 0x1e410b8337043e 0x4c42da4043842e 0x1f1c12280f4808f 0x192c4e9801880b7) (w 0xa741b080c101a2 0x8c61978246843f 0x85c0e884a90976 0xa7400f80430ea2)) (q (w 0x75c2d089b306fe 0x57402d856703a6 0x10c10f801f0ea2 0x1c5a02dc73b042e) (w 0x16c02e806b04e2 0x1e40a4821704fe 0x20743ca405b842e 0x255412280d100d6)))) (q (q (q (w 0x1c5c41387e91352 0xd9442189bd07e2 0x7c0218751042e 0x185203cc963000e) (w 0x5260038461100a 0x21ac2b385a10461 0xcec4aa8149021a 0x17dc02780791132)) (q (w 0x10c3a8821712c6 0x1b5c39d805b003e 0x1c5c1c1826880f3 0x91a0a4c05d00d6) (w 0x1c5c2d083cd0e86 0xecc0ad885d0ace 0x255403c801f0292 0x43419788b50676))) (q (q (w 0x10c3a8804f042e 0xf84201885a8293 0xbfc2a2814906d2 0x1e439d805b042e) (w 0x146c43389e48293 0xecc38b88030a82 0x118c1f083690d22 0x10c3a8814908c2)) (q (w 0xce403c873b00b6 0x11a02dc9b5042e 0x2cc4004047825e 0x1e610b805b0b6a) (w 0x1f8c29881210621 0x24842cd82090f16 0x6f42a78573060a 0xadc17882190636)))))) (q (q (q (q (q (w 0x1a41074121856a 0xc14183829f0b06 0xadc15a8121042a 0x1d3439e87090d46) (w 0x8b410b8047003e 0x1b5c0218751048a 0x16c2da8093136a 0x16ec07787348243)) (q (w 0x153448c877b0dce 0x18cc3b785930bde 0x1684035806700d2 0x4843c089c109ce) (w 0x1a8c0eb80830c96 0x91400f874d0e12 0x26d436b80430ea2 0x19e02d85b50126))) (q (q (w 0x164c38b836f0549 0x27042d0805d00d6 0x10c3a881210f02 0x1a64da86d7003e) (w 0x22644e186910711 0x7ec03481d3112a 0x255403c80671366 0x1cec0e885b50676)) (q (w 0x11c4da822d0086 0x2262033c21700b6 0xe6c1554069937e 0xc1203cc1fb0976) (w 0x1d7a049c31b0426 0x114c16e800d098e 0xcec4aa80830c96 0x1e44d981d70ea2)))) (q (q (q (w 0x1cec021806700d2 0x74402d822d042e 0x24a006c9b50dae 0x2c00681cb04f6) (w 0x85c02d804700ce 0x13443bd400d936a 0x1f62033c24510fa 0x1e61bd8461137e)) (q (w 0xe241b08363118d 0x16c023873b00f2 0x7444db81fb042e 0x26cc116821700b6) (w 0x1dbc2d2855b00ce 0xd1400f82470b42 0x26d436b800d0eaa 0x1e63a680430ea2))) (q (q (w 0x13b2041c3a10d69 0x1184035807307ba 0xcec4aa80830e2e 0x1e42da81fb06d6) (w 0x1dbc2ad80671366 0x91c15d85a10b4a 0x26d436b800d0eaa 0x1a8c39d81d1068a)) (q (w 0x10c3a8874d0e12 0x85c02d8047003e 0x9fc10b80f5045a 0x26f4477400d842e) (w 0x14542a2401f8a8e 0x11e21384708087 0x1d2a02dc06b03e1 0x1002033c24509e6))))) (q (q (q (q (w 0xde41b4846107fa 0x1ce3488035005e 0x1cc203cc3e108c1 0x3429b843308e6) (w 0xa43894083883e 0x75c498805d1366 0x255427280c102ba 0x1d3c41285150676)) (q (w 0x23fc39d841f0106 0x13c2c983170636 0xd1c2d085670bee 0xc1c4da86d30572) (w 0x197c18989a902f6 0x3429b8217063a 0x30409c80f08107 0x158419d89550b22))) (q (q (w 0x1b4c15c83470b46 0x26a40bd8307136a 0x85c18e865f0626 0x306041800d0a6e) (w 0xe9c4b189330e2d 0x205c21e818f12aa 0x11c439884730676 0x169c2f1873b0182)) (q (w 0x16842b385f7009e 0x26d436982b9068e 0xc4c4d4817b060e 0x14dc10b831d0cbe) (w 0x70a060c083001a 0x12bc3c481d303ae 0x1d3c34d852709f2 0x17dc02780830182)))) (q (q (q (w 0x16842d185930eca 0x74415c817b068e 0x197c18989a9060e 0x26d43698217063a) (w 0x70a041c00d0a6e 0x149c0e981d7095e 0x168c2c987650f12 0x1a6c1a384f90b42)) (q (w 0x197c18381d102d6 0x26d436982bb063a 0xc4c4d4800d0a6e 0xcec4aa40c1842e) (w 0x85c02780c101df 0x1cc2060c2170672 0x3d60b2817f08ee 0x3429b80c10e9d))) (q (q (w 0x1ac11e87948183 0xcec4aa84f301a2 0x26a4183852f0a7e 0x13c4da86d30626) (w 0x130c3c8896301fa 0xc5c18d88ff05ca 0x14dc0418647042e 0x5fc0608121801a)) (q (w 0xc4c4d4831d0cbe 0x3429b85f7042e 0x53449a85328273 0x25541ea893f0f66) (w 0x119c23485670676 0x91424c85e50b42 0x17dc02781390e96 0x1c1c34e873902fe))))))) (q (q (q (q (q (w 0x197c18989a9060e 0x26d43698217063a 0x1cc209cc00d0a6e 0x191c0608139123a) (w 0x30600685370106 0x159209cc36d063d 0xd1c2d08567029a 0x52615d8431085e)) (q (w 0x30207ac0f50cbd 0x1840a4418f90ca 0x1c1c34e873901de 0x1cc42fb804f0cbe) (w 0x3d44da86d3031e 0x3429b831d0182 0x85c18989a9060e 0xebc3f988ce81df))) (q (q (w 0x1ac05e87b30e26 0x564299801100ba 0x434097813102b6 0x197c383869d0e72) (w 0x17dc02789b50da6 0xc7418989a901ea 0xc5c18d88ff0072 0x14dc0418647042e)) (q (w 0x5342db4149801a 0x104c38b806b0792 0x197c383869d0e72 0x17dc02789b50da6) (w 0xc7418989a901ea 0x1cec0068537042e 0x1c4c03783ea829b 0x106c05e80e31262)))) (q (q (q (w 0x52403c814d082a 0x3bc317833b12aa 0xd1c00c85a10ace 0xaec2138431085e) (w 0x13c4da86d3060e 0x3d42fb818f0e62 0x20c32380c1083e 0x26a418b831b11fe)) (q (w 0x14dc10b831d0626 0x38c49b406f801a 0x270c00881a90176 0x81405180690676) (w 0x1e440908367098e 0x26a407a85f7031e 0xb9439d831d0626 0x23fc037874f0ec2))) (q (q (w 0x191c10b83170636 0x107c00685370106 0x29c23040698182 0x226203cc0bb025e) (w 0xd8c1b285150a6a 0x41419d81a88147 0x9a053c2e5126e 0x25542d9871700d6)) (q (w 0xda419d83af1086 0xc1c383869d0e72 0x1084212804f0da6 0x29c05e873112c6) (w 0x1d3c03480a300f2 0x3d42fb818f00de 0x191c060841f1352 0xc6c47f89b50106))))) (q (q (q (q (w 0x14dc189831d062e 0x9e39d8217001a 0x20041d5802b0a2d 0x2b401d8873118e) (w 0x29c0138361098e 0x1d3c03480a300f2 0x30420f818f00de 0xc6c47f80830c8e)) (q (w 0x85c18e8313062e 0x9e39d800d0a6e 0xae2b487651031 0x26c44c782c90c1d) (w 0x2554086800d0a6e 0x1a64b18217025a 0x1be078813b068d 0x26c40a985cf0e9d))) (q (q (w 0x107c21f843d00f3 0x4341a289b50da6 0x14dc093865f02d6 0x85c0968955001a) (w 0x245c034408388e6 0x20c00f89bd0e9e 0x49c32f816b0e76 0x4b44aa800d0a6e)) (q (w 0x7e01382170a8e 0x1e0412282b50081 0x138c19c8219009e 0x1ce410b82f10e96) (w 0x10600685370da6 0x1cdc15c806f1045 0x26cc02080fd1362 0x16842ef83690c16)))) (q (q (q (w 0xee402185610886 0x1d3c2b4856b0ace 0x17ac068886b1066 0x7444b18805137a) (w 0x4344da86d30e76 0x49c32f816b025e 0x85c2a3812d12aa 0x7c39880270a8a)) (q (w 0x11ba020c00d0a6e 0xf1c20b4043886e 0x5640ad80bd00ba 0x22bc3e94069821a) (w 0x15a42b387650b42 0x49c32f816b00d2 0x1514284812d12aa 0x4c40088383004e))) (q (q (w 0xaec0208217025e 0x3429b89b50da6 0x21c0b389b080d3 0xaec034841f0872) (w 0x1b4c39d80430e9e 0x197c0b5810d136a 0x25540068537024e 0x10e0208217025a)) (q (w 0x107c220843900f1 0xd144da86d30e76 0x49c32f816b021a 0x4b44aa800d0a6e) (w 0x34c041042e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1982578),(7,1026919682631073939),(8,80273610948714),(12,14362787926),(13,846849518089030855946956030024),(14,1044953874698936455),(15,133056007725121),(18,1099010265910526159),(19,1982653),(20,1040456872476926094),(21,10588976097641707798553),(22,1035941725427007655),(32,133055269527617),(33,8929309612998764224577),(34,505132735110939353507041583249),(35,12987052816778924843040),(36,1035928528602734689),(39,1425454),(43,39216363952735839507381492535377657994),(44,111611974123661),(45,71946493708433412669367604883407241247),(51,71335183439205135435571247),(52,8929201524958238564417),(55,53174799136369103457312189370161373206),(57,37887196794271075971447588481408286855),(63,1117027414004408500),(64,116009685147786),(66,3914970572158663051960631071744140),(67,10588976082247068614688),(69,708166386717913395039578611738),(73,842270998464249995),(74,708186330525489717430808944659),(76,1288108110657085466),(77,103375628089503363965288518),(78,282270278373146871828672757766),(82,134700644655253),(88,133605830647955),(90,9187573048774825017497),(91,2271889873848535090615370587144226),(95,15200662100674456518688),(103,8296213655892576140887563882962958),(106,716156463526002742),(108,972895730905047175),(110,1026919683100868776),(123,35365286459710967164330002),(127,15054083459546891345990),(133,14315123814493300736017),(140,14206428078128464511811598),(141,6715331001493094449206),(142,12953460790),(145,1031447472856350753),(153,7637789802918334128274),(156,31133049944360135990435854),(159,58035413048530560877863067),(161,596723672151622855429420433433),(165,1860035030454779926),(167,945858186933665938),(169,1116998272919207993),(176,86441406191734919298015257),(179,10551785325185745502233),(183,36573216146123571549315086),(186,702640711069343775),(198,15100797073),(203,71636418373601597629653014),(204,15100780689),(209,1261651),(211,37222278540424197716425408041853223048),(216,194621209395299),(217,91819019944070),(218,1067478468093370536),(219,98416089710726),(220,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,72542633523834856305410182),(232,1982691),(236,10846928735012546469894),(237,10847144907794660253702),(238,1085494517078286505),(242,1044962122311065646),(244,8892371093802672767158),(245,63774084003459423694700566),(248,71946493676246668789299004826024402958),(253,8523413684433464967302),(261,9150449853946866901047),(262,1080966172666880043),(263,2170465435547780508135207559380998),(264,16308986003),(267,1982650),(272,1450157),(277,124806650757288),(284,614090803521200656040561279112),(293,11806208971389213605905),(294,123616834470152191827386402),(295,1080959577744744497),(307,1080969475564880016),(310,11289920815357093109778),(312,113812943519879),(315,1094477525801844870),(316,837769598330101906),(318,1089973376486105234),(319,1531950),(324,837771247731761298),(325,1482931),(326,16712097980),(332,711652309847171095),(333,132507057668302),(343,8892371093253520957623),(358,1121521114201645228),(365,963870386016215063),(369,1540213),(371,1121522214183026840),(373,134706483388595),(374,11806208971939372072977),(375,1116998273120706712),(385,6936818042713322913946),(394,1008911880251703329),(396,12617883789),(400,1121529913180430504),(401,7747988333813628657678),(402,12953559208),(404,815239504021635225),(425,16174653597),(426,1008910232930549856),(430,136355885244595),(431,14794739153262386675778),(440,12027736546106405347334),(450,7121262966551994310710),(453,8486470661088258187398),(454,160950038534037874867708354574),(474,1080977172481187894),(475,130302598029450),(479,1080987069697146934),(485,19647258394216945615585294),(491,23878683279857277890461727),(495,1522279351851835410),(497,133605092925618),(499,1040455772629557383),(502,1094493471136735379),(506,34155069282443334821085215),(507,113652751966364216383176756),(529,20106601897586841678289148997976522786),(538,1026944424662982860),(539,1121521666105204940),(540,1026940026482163865),(541,1080963972637253686),(548,1026944424662892697),(555,616567590146598210915469172888),(562,73450766964290252902662348),(565,30226576963107594317611036),(570,123709554942105),(573,65289410679054060817121415),(574,4316799350066922192914),(575,1884387),(576,16308740243),(577,23879015370781403396653070),(589,108203325431494843432378406),(601,13282160193960348811304),(602,136905372803299),(608,75264524628593670587252920),(612,1117024664621465768),(613,13893156879),(614,1044962121035997319),(615,927841586380193809),(625,131957301805228),(627,19647110815764054913835025),(628,7121235930108675588232),(630,26297162157928485549760526),(635,23879015370789649801011222),(640,73753441132027985081565363),(646,1675403390463148084),(652,8486430102296889712670),(653,1117027414004367540),(655,136905506963634),(660,16309215386),(661,9039881982802352586920),(668,12322780866295170981919),(670,219909976834106),(673,100949106358957323512569887),(676,14351864145614343323654),(677,1441255788969918496),(679,14315123789751604543522),(680,2312442300355490579888528234397714),(681,14942159955973048975366),(682,15089733908562725388294),(683,15089887040847405711394),(684,3449143),(686,3514655),(687,3547439),(689,3547417),(691,3383583),(694,1121530462063755417),(695,3547423),(696,14499591230488700059682),(698,14794739135668052885538),(699,14499591248083033849922),(700,3187015),(701,136905506881720),(704,8782877627634299040958023794376726),(706,102809639051279),(708,2810191),(709,3186995),(711,26296202859679909463449626),(713,3383607),(714,864771402066083904),(716,3547447),(718,247606446115881701997610811420),(719,711649014735487006),(724,3547457),(725,1040449725516685447),(726,282280555201983913344918634514),(727,3285347),(728,3318087),(729,14942313105852063088706),(731,15052993570294320398402),(732,1116972981198831736),(734,55616823422433217888854151),(736,12618009843414642122777),(738,3481935),(741,3187027),(744,3383639),(745,3449175),(747,134156257730733),(749,7564079388915934544008),(750,1094500067199631499),(753,3514721),(754,29319845722916825407553568),(756,4464634531228745654297),(757,299610809168213914323033251866),(760,3449191),(761,3481959),(766,133053122240658),(768,123615100291544634567647238),(769,1008886590141939808),(778,16376529100),(779,8560329705974532849870),(780,1445722007819452472),(782,1008911876761067551),(783,1008911880251637793),(784,819754099772031030),(788,1080972771884908641),(790,846764701547470988),(792,932325396946477086),(796,4624946528242012128239033869631632),(806,1117015867252736089),(808,1117015867454570701),(817,9150404801458388541468),(819,299615645461891771489036132384),(820,131953878499435),(830,132503769030773),(831,4665345443835390588589431562035232),(835,100066296332342),(837,819735405792378934),(839,837749804301860922),(840,13893214362),(845,36574286084320138514333728),(847,72846488039968136470396960),(850,13758980284),(851,100067302621214),(853,1654931),(854,16376045725),(855,869296444452053046),(858,8523422699330979029146),(859,9150634522432981614804),(860,968387732895309959),(862,133605831139506),(863,8966135551548611543186),(880,9150593984536695742522),(907,16242032718),(925,1982693),(939,133605160050886),(942,9150621011627119288416),(945,19647110820264355939139598),(946,3449209),(947,6752269527285920596103),(949,127007485845639),(950,1292599621294161976),(952,1040450824424702118),(953,36574286124867380446691360),(954,9150666047630171045977),(955,5030644245775963120674594247737542),(956,1695883),(958,1117024664016781432),(959,113812742398087),(960,11806425149669892284448),(961,2398346971400487747601),(962,136905507012792),(963,8412683683694915035271),(964,11437526296992653131814),(965,14508844018487257410519054),(966,18438295676613867996438542),(969,136905506832562),(970,19647258394216945615552526),(971,13557293213),(974,2629943),(975,1094500067468443802),(977,195611453197918226425913270294),(978,229),(980,1292581477405999126),(981,12655011433898922795096),(982,131955221282913),(983,9150593984536427307062),(984,9150593972441799458873),(985,14315123807345938333762),(986,16309330098),(987,19647258394225192422604814),(988,136905507012824),(990,16174915760),(991,12617969311018801094687),(992,7637843854910089724038),(993,14094557323),(994,837768498281513018),(996,16174620839),(997,16711983288),(998,132505715417264),(999,127007485706375),(1000,16174096433),(1002,118211392684167),(1003,64987400504012844940984455),(1005,1121521666105114777),(1006,2028404384168011861222355525255174),(1007,13872496542762679066649),(1008,455616342022563348727372857480),(1009,19647258394225192691040270),(1010,1116976274834137143),(1012,14094393503),(1013,13872496542762075086873),(1014,96718529974000387191210001),(1015,113262180835425),(1016,1933429),(1018,1998909),(1020,7084261359569871495198),(1022,26599578134303431016529945),(1023,19647258430258388293386262),(1025,1933493),(1028,127007486189710),(1030,26296202859679909463449614),(1032,11806208974138932191257),(1034,15100797085),(1036,13872496542762007986201),(1037,7084382990303170535576),(1039,118211594018951),(1040,113262181089377),(1042,136905573990569),(1043,15839273147),(1044,26599578134303431016529942),(1045,16309215434),(1046,6973675491067398676618),(1048,1999021),(1049,14094549196),(1051,1117010367815549017),(1052,8892371087754754637968),(1054,711647913545687070),(1055,7637843854910693818512),(1056,1466515),(1058,16926990841650492131721238),(1060,1008919578712080442),(1061,26599578080272879938953242),(1062,1085494518957400233),(1063,1040449725516931207),(1064,10552483413916058386463),(1066,13825949774),(1067,8560109002096946831414),(1068,10551929468962868559903),(1069,118761685926023),(1070,13893189767),(1072,133605831123154),(1073,1843233),(1074,1843289),(1075,16711950551),(1076,15906521293),(1077,10551929453568162258970),(1079,289712427268365160154757873716),(1080,13208413754460270772294),(1082,837756402579759239),(1084,1121530463808970968),(1085,127008761307271),(1087,16712098028),(1089,11437373169657520209951),(1090,16309387477),(1091,12618009843415447429145),(1093,136905372827879),(1094,12655011418502538395680),(1095,10551929453568162258958),(1096,14352192925980401221638),(1099,711647912471945246),(1100,1121528263913078984),(1101,1720347),(1102,614427),(1103,680011),(1104,1044962118284271751),(1105,16376537293),(1106,16175169709),(1109,12483543070),(1110,1085494518957662409),(1112,14094393501),(1113,133605830877365),(1114,15839223963),(1116,15101075613),(1117,16309305557),(1119,130305752416427),(1120,134156727894231),(1121,1121529914053001416),(1122,113263389130890),(1124,9187573055923261432008),(1126,9150422813659485626426),(1128,127008761233513),(1131,65288746528717261354746001),(1132,9150548930945954291766),(1134,133605830877331),(1136,113812943659143),(1137,1121529913180627159),(1138,1098983874678390940),(1139,14508844018487257410486289),(1140,16174678189),(1142,1026919682631073959),(1144,931005871798895159290219675704),(1145,133605160050823),(1146,123615100178952994481725446),(1147,13557522589),(1148,132506654736553),(1149,15033172027),(1150,75264635322574957832405161),(1153,2398328957001978265617),(1155,127007485730951),(1156,1121530463808970936),(1157,1121530462734844057),(1158,15100780697),(1160,132506654941360),(1162,14362820694),(1164,15100747921),(1165,68006541987842023718584352),(1169,963870386419859479),(1172,6936754982421794029713),(1173,9150512902143969075257),(1176,10551893420373096783894),(1180,133054732312673),(1181,23878683284360327426474001),(1182,9150404794861318774800),(1183,123314123386407213708361757),(1184,206716307021912),(1186,6383294111765278867592),(1191,779210707002671249),(1192,55617266144289887205113992),(1194,16241639454),(1195,1080966171660509242),(1196,1022417731935420554),(1197,1080977172749623354),(1198,1008911880251736097),(1199,102264380407942),(1200,102266662387880),(1202,16107651184),(1203,16644522104),(1204,12483739702),(1205,7600896314764337471503),(1208,8855473044873370263623),(1209,1522279351851835399),(1212,15436562534),(1213,8523418197380820164758),(1215,113812742217867),(1216,9150593986187239162008),(1217,1022435325195247754),(1218,15906480282),(1219,74961665925842512922214550),(1220,12483493912),(1221,133605092483211),(1223,963853891262038105),(1224,15033909344),(1226,15975389310328250949664),(1227,12886425664),(1228,12483747904),(1229,1499200),(1230,55616380669045303061651592),(1232,7748470262960195641433),(1233,945854338441560198),(1234,9664159760),(1235,16107626608),(1237,13893214343),(1238,37222765357868766613652257921465188488),(1242,1982647),(1243,13893066891),(1244,837768496536436870),(1245,14094549131),(1247,13758849163),(1249,14429937811),(1250,1026944424528699595),(1251,16309199054),(1253,1022430925538082954),(1254,118761685377159),(1255,1008911880251326497),(1257,8412683683695116361863),(1258,16926990787607296603275286),(1259,8892168412026620747834),(1261,1499182),(1262,132506654941233),(1263,8264961087019841667105),(1265,10551893412126692392977),(1267,1302574),(1268,1067478470241116360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c32380e308f5 0x14243a7851b0fbe 0xacc33f804e80f3 0x85c4e984c10672) (w 0xda445689b50da6 0x1cec006853707c2 0x2f423d408383a2 0x15bc0b381590c8e)) (q (w 0x146c03c82930c26 0xf841b480690106 0x1cec02187170536 0x4408689b50da6) (w 0x197c0b5812f0262 0x2942a3812d12aa 0x85c09380270a8a 0x3429b801f0e62))) (q (q (w 0xcc0d340438082 0x216c1f0836913a6 0x10dc03f4033939a 0x72c1ec862f0066) (w 0x10c3a584e30442 0x4bc00883450e76 0x151c1db8545025a 0x85c0938131004e)) (q (w 0x3429b801f0e62 0x217449c40338082 0x1cc409781310022 0x13743a583b3003e) (w 0x9c10b85470066 0x9c200fc00d0a6e 0xce445f403380ea 0x2cc2fe4041860a)))) (q (q (q (w 0x151c23084630082 0x26d40138217003e 0x7c19786fe803f 0x360068537042e) (w 0x1b8200fc48d0369 0x147448a842711f6 0xfa44bd847e804f 0x1b7400140438d7a)) (q (w 0x1a600a81370d1a 0x3cc07882f7007e 0x158c1a3815d012a 0x10342ec85a90ade) (w 0x1e606181711052 0x5409b868d0005 0x3cc07882f7007e 0x158c0ac815d012a))) (q (q (w 0x149434d86130ade 0x1414284850f12ce 0x30c03c83dd06b6 0xcfc4558171001a) (w 0x1a9422f4003866e 0x261c20c8435002b 0xf417b806880ff 0x5640ae80f301e2)) (q (w 0x25403f80bd1306 0x184c183856f0ac6 0x143c4b385250d36 0xf8c24485050a12) (w 0xc48a86bd07d2 0x22ac006899702e2 0xacc19b8989067e 0x6e41c089ba80d3))))) (q (q (q (q (w 0xfb4479875708fe 0x1fe00686bd07d2 0x147c28788310599 0x1a420f807f106e) (w 0x1a619b800d0662 0x265c0618171032d 0x12f41908615122a 0x107c23f887f11c6)) (q (w 0x1e1428f850f0f96 0xcfc455800d0af6 0x20e03483371312 0x20dc001c2c90005) (w 0x265c4b38989122a 0x25619b80830662 0xcf4027878112c9 0x142429286130b52))) (q (q (w 0xfa403f8505083e 0x265c0b882c9012a 0x3404189670662 0xcdc4c4833f1156) (w 0xda418386a48107 0x1424157869b08be 0xf8c244847f0a0a 0xc48a86bd07d2)) (q (w 0x22ac0b88083001a 0xcdc4c482c9067e 0x107c03f88368007 0xc4cc4095866e) (w 0xe19b8967012a 0xc3c284b50a3d 0xe00680690106 0x1ab405e895d032d)))) (q (q (q (w 0x20c419082b112c2 0x21fc1b484a1097a 0x112c229847f122a 0x1f2c2b6890b083e) (w 0x15ec3c2851f0a1e 0xcfc455800d05ae 0x1412034c003066e 0x7aa041c51107ca)) (q (w 0x434092845f12ba 0x12241b485dd0752 0x3427d8614812b 0x26ec4bf87c08147) (w 0x2541b084b70146 0xcdc041833f1156 0x25623f849f001a 0x7aa051c44f08e5))) (q (q (w 0x434092845f02ea 0x28c1b485dd0752 0xcfc45580951232 0x122400680830006) (w 0x9a04ac337132e 0x254053c41f08e6 0x39406b89150372 0xcf419880bd01c2)) (q (w 0x259c00184a10562 0x25623f833700d2 0x13c0ba824f0f6d 0x1edc1228964815b) (w 0x74c056891912ba 0x21541c4806b0956 0x151445183070ef2 0x494415845f09f6)))))) (q (q (q (q (q (w 0x3400285dd0752 0x265c244847f1156 0x228415840b3809e 0x30623f89590372) (w 0x19e122866900cd 0x19c48c895d0f6d 0xc1c0358221015a 0x151c42a84eb001e)) (q (w 0xe9c0e981e10a26 0x1204158850510d2 0x30406b83ef0d56 0x22ac19e804f0166) (w 0x25423f8003067e 0x34041848906d2 0x3e19b8331132e 0x8dc11a82450419))) (q (q (w 0x5e429d86e280cf 0x1182056c9970c3a 0x56c086861509f6 0x3403385870aba) (w 0x2ce4d2862480cf 0x174035802910a9 0x1eda014c47f0912 0x2152060c78d13ba)) (q (w 0x35e31283cf107e 0x275c3db85130fe9 0x30406b8911047a 0x265c0e984a300ce) (w 0xcc4056800f06c2 0xcf402780291322 0x22ac006808308fe 0x1ea2033c337067e)))) (q (q (q (w 0xdac0ae8915004e 0xac425580bd01ca 0x22ac056802900ce 0x2540418967067e) (w 0x1a419b80030662 0x3423f833d009e 0x3e001800f0146 0xcac28481751235)) (q (w 0x13842a38541060e 0x2464051848906d2 0x25626f88a480cf 0x53c34d80a91341) (w 0x13ec183832b08c2 0x13842a085470a12 0x9a051c48906d2 0x2584033841f00fe))) (q (q (w 0xb3c4cb82d30596 0x34041800f0566 0x22ac001806912ce 0xf1203fc337067e) (w 0x20cc08683770132 0x185404384fb08c2 0x264405680a306c2 0xacc167899700ce)) (q (w 0xcfc455806912ce 0xb2c4b0809500fe 0x11fc007800305a6 0x3e00683370106) (w 0x1d9411088e911e1 0xb4c4b082ed0b46 0x142445980030566 0x265c006800f0a06))))) (q (q (q (q (w 0x13c19b80690662 0x126c2054067867a 0x74c2ec85f509ce 0x19c34682b100b6) (w 0x90c1eb86dd0dca 0xcfc45589190166 0x141c1ee89670006 0x13c0348331132e)) (q (w 0x24544bc836d067a 0xcdc006800f0d7a 0x56c44e83bc80cf 0x17642ea856f0b8a) (w 0x19c013807f8816 0xf744b3897906da 0x3c35e89150a0e 0x22ac0358069001a))) (q (q (w 0xcf40278337067e 0x1834468852080cf 0x213404a89608147 0x3445983cd12ca) (w 0x19c19b800f1322 0x14841b588d08183 0x16c309886500fe 0xf5c34686dd0dca)) (q (w 0x30448c80b30486 0xcfc455806b00ce 0x140c28489670006 0x1af448a850707ba) (w 0xcc44cb800d001e 0xcf4027833700d2 0x1a42033c0bd00b7 0x243423984490266)))) (q (q (q (w 0x35e26f89648183 0xc1c2d485470f02 0x149434d89610c26 0xb2072c2b305a6) (w 0x1de40d981e703be 0x19c42a833d0562 0x3400788dd017a 0x142445980e5066e)) (q (w 0x9c19e804f132e 0x123c03388550182 0xcfc00188dd0a06 0x3400786bd12ce) (w 0xb619b80690662 0xacc15882710365 0x14941b483ab00ba 0x1834348846302ba))) (q (q (w 0x17642e8810d0ade 0x304013840d1052 0xcfc455805b10aa 0x237404189670006) (w 0xf74281848f0a12 0x3c35e89150a0e 0xb40348337001a 0x1ad4265815c80b7)) (q (w 0x20a42ec810d0ade 0x26440138049081a 0x11ca033c91512ce 0x19c060c47701f2) (w 0xe740f2406781c2 0x15bc05189310712 0x12420685d90ba2 0x21540608991004e))))))) (q (q (q (q (q (q (w 0x38448a896700ce 0xcfc455802d00b6 0x1af404180690006 0x140c2478509066e) (w 0x34007850707ba 0x11dc19880ac8007 0xcfc455800302ca 0x20c0064003866e)) (q (w 0x195429d865e801f 0x16e19a88aa805b 0x19e0bf899702da 0x1a612d82df06ad) (w 0x258412a82290109 0x151c2a2851300d2 0x9c2042c00d064e 0xda41d681bf00ee))) (q (q (w 0x1560e4805500a2 0x97c038806d0381 0x154048808904a2 0xf9419489610072) (w 0x47c3cb8461129e 0x59404280ad1156 0xb4006848108da 0x16c4cb406780ce)) (q (w 0x2cc0c1817700b7 0x5cc02d406780ce 0x16e03389890302 0x59402d84771321) (w 0x151c020846280b7 0x2572033c31d024e 0x11dc033833b065e 0x1a202dc05b02ca)))) (q (q (q (w 0x1c1c54069833a 0x2463e189ba810b 0x1ba051c485016d 0x5e42f5406f82f6) (w 0x18412183ca815b 0x10741c3847e816f 0x2f41f486bd0183 0x3443581590032)) (q (w 0xdc2072c05b0006 0xa9c24a84b3079a 0x17342bc83df0142 0x16cc1af87b30bf2) (w 0xe4c238846907e6 0x3d612188e681df 0x3da07cc37906d1 0xa8c14183fb012e))) (q (q (w 0x31415f87eb01e2 0x17642cc8563085a 0x149207bc5d10c1a 0x41c20f80fd85c6) (w 0x41606d80070176 0x1e5c0a8805500b1 0x41402ac11f030a 0xeb202cc1c5000e)) (q (w 0x42423b807b0ca2 0x47c0c2879702c6 0x168c3b28059065a 0xd1411e81fd0696) (w 0x7144b380db000a 0x1c4410899080b3 0x6140b1847700f6 0x36c1a2832d023e))))) (q (q (q (q (w 0x71402a4105838a 0x1ec1e7885480ab 0x1141cd80b3005e 0x11dc4c8865108aa) (w 0x16f40fc81c501b6 0x11600780db0206 0x1fb42d1876501f9 0x9c0598341009e)) (q (w 0x2ec022818b0312 0x16c02c810500aa 0x259c15d800f000e 0x35a022c00312d2) (w 0x41c328805707b2 0x6144c880b30176 0x1c002818b0312 0x18b202ac22d01b6))) (q (q (w 0x15408080bb0632 0x149202ac0db000e 0x1d9420f80578fe2 0xd1c05d85a3020e) (w 0x166183832b044e 0x107c133867d0a49 0x1ee08081070312 0x1ec05d81850c59)) (q (w 0x88c1a585a30eca 0xd040278055047a 0x114174896100b2 0x1c1a2840900b6) (w 0x259c15d800f01b6 0x116001833b12d2 0x15a02ac3d912c9 0x9a02bc5a30eca)))) (q (q (q (w 0x279a02cc41f08ea 0xda427080570fda 0xd40598961039a 0x16c02280370062) (w 0xc4b482bb001e 0x102419d896700b2 0x15e0c58476808b 0xf344bc876b10a9)) (q (w 0x15c4c889e70cce 0x16c1b488a312ca 0x73c00189690576 0x40203dc00d0a26) (w 0x118c147829502be 0xeb400685130a8a 0xd8406d800511c2 0x164022807b006e))) (q (q (w 0xcec2048967001e 0xf344e58854808b 0x21e202cc007000a 0x1ee28788c908a6) (w 0x11fc03d805912c9 0x1ed428785050a3e 0x114423a407b801a 0x35c03d899081af)) (q (w 0x206a022c33b008a 0x21e43e68545051e 0x1644b288c91212 0x11fc1a282e70a1e) (w 0x107c0a54059801a 0xc1c1a384730b42 0xf7402c89910a8a 0x3428f850f0a0a)))))) (q (q (q (q (q (w 0x262415c80c500b6 0xc19d8969008a 0x1634125857480b3 0x184c372826d0b52) (w 0x1a6c186830f0616 0x47c284802d1032 0x118428281ab0142 0x2cc1ee82a50546)) (q (w 0x2fc0c6840d0b26 0x16c00684f5111a 0x25a44c482b9018a 0x16441b89670006) (w 0x1ee20480450676 0x1184037811f0059 0x184c1ee85a90ac6 0x31440c85e90ee6))) (q (q (w 0xbcc151406f8572 0x3dc2d48599068e 0x14141ee840d0bb2 0x1ec4c8806f0a12) (w 0xae402c8967106e 0x13d40228989018a 0x25a4204805b001a 0x16ca022c0030676)) (q (w 0xfe41cb81bd0dba 0x7bc17982810762 0x250429285270356 0x183415282a308e2) (w 0x17642e885990bbe 0x16610e8427081a 0x1a3c037c8910a9d 0x1bc008407b8d1a)))) (q (q (q (w 0x4603d853b0d3a 0x58a037c24113cd 0x4940c287970096 0xc24186868f005a) (w 0x1ce429d86e48097 0xd1c02c834a80f7 0xaec20685d90b52 0x14ec36e4059884e)) (q (w 0xfe443740d78e0e 0x149423883910762 0x17443b285e30816 0x109c2d085a30b4e) (w 0x874037801081b7 0x13d406d83470696 0x4606b807b001a 0x12a42aa803d0371))) (q (q (w 0x12bc1d889790b6e 0x74c24a836b0722 0xa84205852708e2 0x164c2e887650bc6) (w 0x168c2d3850b0506 0x12c1a3869b0b42 0x34c4c480110376 0x16405e80c50196)) (q (w 0x1ec00683dd07de 0x4621382bb01ae 0x4a4016830b0d1d 0x1a6c0488461023e) (w 0x109c00885050a12 0xaec022805b001a 0xc19d896912ce 0x144c09489b88023))))) (q (q (q (q (w 0x3428284610122 0x12e446840c807b 0x15c4c48837018a 0x444c8803d07ba) (w 0x102402d89670576 0x11419d800312d2 0x16a42a5828c8023 0x26444c488870bb2)) (q (w 0x1e1422687db0566 0x17741b084bb0f72 0xf741f781b90256 0x143c3da850508fe) (w 0x3402280110a3e 0xcec001896900b6 0x11fc41888fc8023 0x3428f850f0642))) (q (q (w 0x25c2d6403d8f4a 0x3c415185c1072a 0x158c2cc85d101e6 0xec41f986130c1a) (w 0xafc28487730a4a 0x3427a89670a0a 0x31406b807b00b6 0xf74214800312d2)) (q (w 0xb7c16c8960808b 0x4419a899680af 0x15405940118676 0x220a037c25d00ab) (w 0x176407b82f90b32 0x13d402287bf0ffa 0xc4b4805b001a 0x11628e80111156)))) (q (q (q (w 0x8a41b5808d0c51 0x223c207805d09be 0x18342a3856f0ba2 0x151428485250c26) (w 0x109c022898900ae 0x4445580d100b6 0x11dc4c8800312d2 0x15e1a8834d0566)) (q (w 0x15e02b803d12cd 0x223c1998029009d 0xf743df85d90ade 0x3404185050a06) (w 0x22ac01e8967084e 0x16c00189690022 0x6fa046c4771322 0x3161f784fb10f6))) (q (q (w 0x2a41b4803b0201 0x117c0a780a5074e 0x1eac4bc403b88c2 0xec1ee80c50f7e) (w 0x25941e688550ef2 0xc9c29f834f09de 0x109c284800d064a 0x1a4037403b9156)) (q (w 0x95412b805480d3 0xec1ab806912c2 0x11201dc00d0a26 0xec4c48045857e) (w 0xf44b38427011a 0x26443da808300ae 0xc006896908ee 0x3ba01dc32f0022)))))))) (q (q (q (q (q (q (q (w 0x172c29281f512e6 0x103c23884670216 0x174c2ef85210f7e 0x15a42b387650ab2) (w 0x64c059802d10a2 0x1ec00684f5033a 0x15621380d101ae 0x109c001804512d1)) (q (w 0x116197803d12ce 0x17c23385490215 0x15bc2ef888f08e2 0x43c2ec85d10d1a) (w 0x20a420681130222 0x142402a405781a2 0xb402b83dd0a0a 0x26240ce81930166))) (q (q (w 0x16c0068427008a 0x1ec00189690076 0x259c00888ab01ae 0xaa022c32f007a) (w 0x3428288510a12 0xafc00888ab00b6 0x1144c881a11312 0x25a401e89670076)) (q (w 0x3da015c003065e 0xf74414840d0226 0x262441b802d0056 0x1144c881a10336) (w 0x22ac068803d12ce 0xc01d832f12d2 0x102402d800d09ea 0x10b403c402b8022)))) (q (q (q (w 0x2644432804a8077 0x34402d83dd00b2 0x25a415d80111156 0xf601589970006) (w 0x1f72022c409014d 0xfc00b81ab0502 0x103c10e81ef013e 0x223c15282a30f7e)) (q (w 0x16642e8834b10d6 0x184c30685a90ade 0x1424022869b0a4a 0x3415d803d0a0a) (w 0x265c06b807b00b6 0x4445580d10056 0x1fba01ec00312d2 0x2d44c889650d22))) (q (q (w 0xacc4c4890b1212 0x151418383471022 0x103408685d90b52 0x3428780d11052) (w 0xa3c1138960808b 0x15ec412854510fe 0x11fc1ee8045083e 0x147c28787b50a0a)) (q (w 0x22ac4cb803d12ce 0x16c001800d12d2 0x8aa01ec02b0022 0x1514022c31b062e) (w 0x147c287882500ab 0x244202bc03d001a 0x13c3c1863504be 0x1d041b486150672))))) (q (q (q (q (w 0x114183847f07ca 0xeec348871880b3 0x17444358411021a 0xd243ca85a10ace) (w 0x91413f405f81a2 0x164451875300be 0xc1c36c80d107ba 0x16c00685030a8a)) (q (w 0x1a140158703007a 0xc20f80570022 0x8c03a89ac80b3 0xda4326803704e2) (w 0x16e442e83a708e6 0x102403380bb136e 0x144c1f283ef0e82 0x15c008802b00b2))) (q (q (w 0x8e006803d083e 0x424182813d0175 0x1f94104831b020e 0x1e8c08c88ed05d2) (w 0x74c0f180810042 0x12b40fd800500d6 0x13b41b5836d0e92 0x1c0c3a083dd00d6)) (q (w 0x8602786d901a2 0xce401080230e31 0xf9402c851309f6 0x107c02b868507de) (w 0x4402d8003001a 0x16e2010c03d0056 0xf141b483ab06f2 0x24c438c86910786)))) (q (q (q (w 0x223c02e827f0e82 0x20a42ec810d0ade 0x3443df83ef07ca 0xc00686850db2) (w 0xf7401e801100b6 0xb9402a40238042 0x16a43fa834680b3 0x164491840d0bb2)) (q (w 0x15202cc4090566 0x1643c2805f897a 0x4402d80030cde 0x841ee803d0056) (w 0x8c28f847f0a1e 0x143c02f4059801a 0x1a6146800c80bf 0xda408689850a81))) (q (q (w 0x12ac491839b1052 0x1a402281f905ca 0xff402c805f0f0a 0x143c02b87b508fe) (w 0xf7401080230a3e 0x102402d8003001a 0x1182010c03d0022 0xf4011c53f116a)) (q (w 0x15e00680210a0a 0x844419877f0365 0x12ac1cd83610122 0xe7c006850708fe) (w 0x541b440598736 0x1d0401e805700b2 0x843c985050a22 0xd41034015801a)))))) (q (q (q (q (q (w 0x118443488b480af 0x14441b4803d00bf 0x843c987410a0a 0x844194069801a) (w 0x1be1dc806906c2 0x1df203cc3611065 0x6e423981e9120e 0x1e4c00180910422)) (q (w 0x34283847f06ee 0x54034806f0e32 0x340108793007a 0x144402f8368802b) (w 0x3401e8505091e 0x17e3fc866a8043 0xd1c1cc82810145 0x1d942d085230a4a))) (q (q (w 0x159c0d5823f048a 0x1e8c3b1880d0ad2 0x1a6068806b1262 0x861dc80790041) (w 0x87424382870845 0x1ac3b18069068e 0x16843d181d50356 0x1a606889310ace)) (q (w 0x1a4037c4730df1 0x174c3df841f084e 0x13b409c856906b2 0xda40358931075e) (w 0xf7419c87b5009e 0xac02d80d107ca 0x340108015007a 0x107c23987ae80d3)))) (q (q (q (w 0x102a040c40900f3 0x20e28e8081111a 0xecc2a0869f0eed 0x21c0ad810d08c6) (w 0xce4027806b00f2 0x20c1b5836d0da2 0x1a436786c306d2 0xac204805b0006)) (q (w 0xf7400a851d007a 0x1a6006802107ca 0x18543e484bf0955 0x7ec18184fb008a) (w 0x118c1d680050126 0x13c035815b021a 0xee402d80030672 0xdb4368800d06c2))) (q (q (w 0x21c446840b06d6 0xf7400a803d00b6 0xc36180690042 0x102400180790056) (w 0x13b2022c0150a3a 0xf402d80798b0a 0x20e022802107ba 0x10243ba84a50eb9)) (q (w 0x11cc25784270a3a 0x9fa046c36b083e 0x184c049c56f1262 0x13ec041808d0a46) (w 0x16c00686150a12 0xd840108015007a 0x20e02280d100d2 0x1e8c1aa81dd009d))))) (q (q (q (q (w 0x12ac27d81d30a8a 0xdb439784b7094a 0x11cc03c80d106d6 0xf7401e805b0106) (w 0x114034800d0042 0x1a600a8427083e 0x1e63df80930bb1 0x16c02280d100d2)) (q (w 0x11601083dd007a 0xf3433b89191079 0x20e422440698d02 0x11cc48c80838672) (w 0x97c27d8054811b 0x12dc48884a500ab 0x225c34f84dd06d2 0x1464034808d0cee))) (q (q (w 0x2fc2e8840b06d6 0xf741dc804b0532 0x1a6337867b07ca 0x107c21384730ced) (w 0xc022866b00d2 0xf4015801100b6 0x1160068021002a 0x1a628e82bb0101)) (q (w 0xf4436a808308e5 0x1fc1b686d10d9e 0x1a41e786cb00c6 0xaec28e8153127a) (w 0x1f3402a861680d3 0x2202ac6b708aa 0x1a2c289822104be 0xda44df88a30f7a)))) (q (q (q (w 0x1fc1b5805503d2 0x102419c804f00d6 0x1b3c1f783dd0772 0x161403f405587ca) (w 0xf7402a86d106da 0x1a448c86cb0876 0xf41ee801100be 0x14740a9800d00b6)) (q (w 0x11415d80210056 0x24643d78003002a 0x102402d82bb00d2 0x54c01083dd007a) (w 0x54022805f0a3a 0x15600180110056 0x246437c842700f1 0x11cc3d8406981a2))) (q (q (w 0x174c3df841f084e 0x1a431389e30ad2 0x17c02a86c301a2 0x841ee804502a6) (w 0xac008805b0006 0x8600a851d007a 0x43431f86910891 0x1bf43df882901ee)) (q (w 0x11da022c41f01a2 0xf7422f83a70c72 0x13d40338473008a 0xbc4008805b001a) (w 0xc3618015007a 0xac01086f50dfa 0x148415e80ee808b 0x1d942ac85df0a4a))))))) (q (q (q (q (q (q (w 0x212c00985690ace 0x195c086859510d6 0x22c423080910a12 0x16c27a83dd0a0a) (w 0x1b0c06886fb0de6 0x84400a84270006 0x156006802b007a 0x165413886910f3d)) (q (w 0x118c44783ab00ba 0x20a42ec810d0ade 0x84402a80698f7e 0x1bf401e805b001a) (w 0x1bd400186c301a2 0x11437c84270042 0x1db2022c0150056 0x11cc4358153083e))) (q (q (w 0x1be4284810d1232 0xf7402a850508c2 0x5428e805b001a 0x11401580030d86) (w 0x1bf402d8068808b 0x84400186c301a2 0xac01086f5007a 0x1ba022c045001a)) (q (w 0xac022841f084e 0x1741384045802a 0xc3d7805b111e 0x15620480150a3a) (w 0xd1c18380410a8d 0x180c02a85670b42 0x1a44231879f0756 0xf4108804500b6)))) (q (q (q (w 0x3420f84730f62 0x147400184270056 0x12541b84041802a 0x154050841080ab) (w 0x18242c583f704da 0x6f42ab854f0b62 0xd2c140830f03de 0x1d942e985a1068e)) (q (w 0x19742b485670026 0x21ac2c789d50c06 0x1040868131024e 0x1a643d787b101a2) (w 0x13d400184730e56 0xbc4015840900b6 0x107c02280210a3a 0x84400a842b084e))) (q (q (w 0x1c32020c00d007a 0x109c3d2804108e6 0x1060108015083e 0x156025808710b1) (w 0xa0434d406981a2 0x141401f8509013a 0xf744478883002e 0x12c0438593081e)) (q (w 0x13d405680bf111a 0xf4178805b001a 0x1a200bc0d1002a 0x16c00186c71256) (w 0x11401080150a3a 0xc3c05b403f8082 0x1f42ab88f5009e 0xcc138893f127a))))) (q (q (q (q (w 0x1a2a034c013071e 0x434056806f90ba 0x26fc00a80450d22 0xc006803d0422) (w 0x1a203cc03f074e 0x2dc0438285058e 0x11c49f88f5019e 0x13c12181f10bce)) (q (w 0x9c4311805d00fa 0x1de434580130066 0x1a24362838f0a3a 0x16c00186530d9a) (w 0x8440208045002a 0xda401e8067001a 0xfc3d2800f00f2 0x12c1ad801680d3))) (q (q (w 0x16c03480d10576 0x5e0208045002a 0x16c06882bb00a9 0x1560208045002a) (w 0xe9c08684490115 0x262034c45f08c2 0xe9c34883c1021a 0x10341b582db0892)) (q (w 0x21c03483dd0816 0x1ba034c409111a 0x54c22483a7137e 0x154365847300d2) (w 0xfc10880170f4a 0x16c001800d0082 0x147401e802b0022 0x1e2200bc045002a)))) (q (q (q (w 0xa0c24a83470f3a 0x26c286801b061a 0x15e42e5860707ba 0x1ecc2d9846b0a0a) (w 0xec41fc83970a12 0x184c02385270a4a 0x3427a85d90bce 0x19bc335802100b6)) (q (w 0x5c02f86790ce2 0x109c00180110056 0x92c1ed403f802a 0x15dc12685570b92) (w 0x10623383b1127e 0xf541b487bd0d01 0x19ec0238041071e 0x8f433c86710cca))) (q (q (w 0x125423e87888083 0xe4c206801b0196 0x14142df80ff07ba 0x14940f985090aae) (w 0x17842e887650a4e 0x3418680410bbe 0x19ac007803d05e2 0x109c01086790cca)) (q (w 0xd1c1a5821d0b32 0x17c337803f0b52 0x440158015002e 0x9c200ac05b0006) (w 0x11241b481a50c62 0x1de42cf885d074e 0x11cc10884770cf6 0x19c32780150cee)))))) (q (q (q (q (q (w 0x8400780170ce6 0xf40158011001a 0x14241f48504801f 0x183400ac5250023) (w 0x34001800f0032 0x124423f86bc802f 0x15f4150822f03b6 0x6427a85710aa2)) (q (w 0x6e0068003001e 0x8ec289801f0a8d 0x13c1f480430a0a 0x17400d81ed0482) (w 0x56c05e80c7019a 0x5c2b3859302b2 0xc1c186830f047a 0x6402d83470696))) (q (q (w 0x5e0068003001e 0x5c2d187650029 0x34001800f0032 0x4c409781b8802b) (w 0x1af400bc0e50a52 0x1b944a086130ade 0xc0078019002a 0x4434d4015801a)) (q (w 0x3c00c805b0616 0x6e2008c00d0006 0x4c4097801b870e 0x56405e8529083a) (w 0x142429286130ade 0xfa435e850508fe 0x16c00880150d82 0x34001800f0032)))) (q (q (q (w 0xea405481b8802b 0x11fc232846108be 0xfa435e88f30832 0x3c00c87b507c6) (w 0x107c00fc00d0006 0x3940dc4015802a 0x157435e8131025e 0x14ec2cb868d0a52)) (q (w 0x6ac344869d0f12 0x3c00c8015035e 0x6e200ac00d0006 0x10e44df89c30b56) (w 0xfa435e801f08fe 0x1ed40a982bb12d2 0x34001800f0032 0x167a010c3450a3a))) (q (q (w 0x14a420e8131070e 0x1ef421c402b87d2 0x76c07885810c6e 0x15c400080970afa) (w 0xa9415181ef0aa2 0x16642b1841f068a 0x633c8665047a 0x2f4294812f0055)) (q (w 0x13d419d866b0002 0x4a400d40018922 0xfa44c58529083a 0x3c404b85508037) (w 0xa94151898903de 0x1a3400d80bd01be 0x44b4807b1156 0x16a42b185990696))))) (q (q (q (q (w 0x1a6c309830d061e 0x107c28480110a4a 0x1af400f850508fe 0x1ed402d84f507d2) (w 0x34001800f0032 0x1182000c021002a 0x3ac07381b90256 0xfa435e847f0036)) (q (w 0x34001800f0032 0x120404881b88023 0x25a4455802d01ca 0x3c00c86bd07d2) (w 0x194a00ac00d0006 0x54033864f002e 0x142429286130ade 0x1af400f8505083e))) (q (q (w 0xc007801907d2 0x40088021001a 0x1644f485468003 0x7c3da83e31056) (w 0xc007801907d2 0x14140118011801a 0xc007801907d2 0x13c43d64015801a)) (q (w 0x117c2a383a7069e 0x10e421f88691322 0x1fac2908989095e 0xa40ad85690eca) (w 0x107c1f483351156 0x265c0068333009e 0x1414284801512d2 0x41f486bd003e)))) (q (q (q (w 0x643da83e300b6 0x60068003001e 0xfa43c9801112cd 0x34001800f0032) (w 0x1e4c28289670046 0xc007801907d2 0xfa444d8001001a 0x34001800f0032)) (q (w 0xe1b684f68003 0x3e31e82c90de1 0x1b02008c08904cd 0x89c43f40158416) (w 0x8042754017851a 0x6a43f0401b89de 0x8628986ac803f 0x187a011c36d0815))) (q (q (w 0x25c438a4029867e 0xf611284ea8057 0x34000847f0a01 0xc40c48102807f) (w 0xf3401288548083 0x26443c28965097a 0x112c22882e51186 0x37441288e308a6)) (q (w 0x1e9400b80010516 0x11da012c00d0a1e 0x115c1988463027e 0x226423f803f0766) (w 0x1e141cf84c3097a 0x2094471828d10fe 0x5c000828b01ba 0x94006850f0f4a))))))))) (q (q (q (q (q (q (q (w 0xa24240832c804b 0x37401282e105aa 0xa3400b80010516 0x245200bc7a5001a) (w 0x9620f842711e6 0xfe08482910205 0x2ca008c2230021 0x228c4624045866e)) (q (w 0x1561f4881e808f 0x7c202cc337002d 0x3e202dc24300c2 0x235c0178651080a) (w 0x9940e481f70ece 0x2464070808f0022 0x4619880750062 0x17e198833f0629))) (q (q (w 0xe0c3c385db0d71 0xcfc091803100ea 0xa2030c1650662 0xb2c4a840298662) (w 0x2e41bc845480cf 0x77c3b388d7005e 0x48c03389450012 0xc4030833f12ba)) (q (w 0xcc40b2802900ea 0x7c2014c0e100b2 0xbdc0d686e50dba 0x56c2af85e50466) (w 0x22ac23885e70ade 0xbd405b402f883e 0x1362030c38d05f6 0x32424982c3041e)))) (q (q (q (w 0x103420585210a4a 0xf4c23583f307f2 0x7c42ec85fb0c26 0x1b7434686e90dd6) (w 0x11403086e50de2 0x13c1c78915083e 0x264401788ab067a 0xe9413384eb09b6)) (q (w 0x2174027805d00ea 0x81c19e8271047a 0x266c35b8455099a 0x1641988013066e) (w 0xb4c0ef81ed0052 0xcdc02a827c805f 0x4d401787d70562 0x1d9c08484050176))) (q (q (w 0x1c0e381df05a6 0x10e2022c33f01c2 0x99a030c0d91356 0x8e2033c07500fa) (w 0x1a7a034c37900b2 0xacc1128967004e 0xfc08480690012 0xcdc022802901c2)) (q (w 0xda402c80611336 0xf41314029874e 0xcc4019827100fa 0xcc03383c48067) (w 0xda41bc80290d6e 0x1840228331074e 0x175a014c85d00b2 0x242038033844a))))) (q (q (q (q (w 0x114070803f0206 0xcc004403d8052 0x101420181010596 0x1140708029007a) (w 0xa602a87d48013 0xf74230810d0285 0x3401489150076 0xcfc45581710592)) (q (w 0xcdc4cb89671312 0x7a019c0590662 0x74227802f026a 0x384003833106d2) (w 0x97c10080350392 0x804266847f1176 0x6c26e8029067e 0xda422e8860803b))) (q (q (w 0x131423f801f8f3e 0x72442e84f111f2 0x258400e801b09ba 0x9bc13982a9012a) (w 0x6e00680010066 0x42405d81470a8d 0x22141b4839f08f6 0x38442e83a709c6)) (q (w 0x8140e4801b000e 0x9bc13989610406 0x20da00ec00d0002 0x149c014c41f01b2) (w 0x5c43c085a30eca 0x22ac00e89890592 0xcc44cb84af067e 0x6c4b2805912ce)))) (q (q (q (w 0x76006800104e6 0x413980590051 0x11dc02f4029801a 0xb24014866702ca) (w 0x259c19889971312 0x4139896500b2 0x15a017c01b001a 0x13344bc802f05a6)) (q (w 0x77c19e804f003a 0x4137827312c2 0x2464004401d801a 0xcf443a82670322) (w 0x77c0e480e100e6 0x7fc0fe833100ce 0x276a004c201099a 0xcfc4bc8009005e))) (q (q (w 0x258400e8201099a 0x4139826f0036 0x26543094009801a 0x12bc455852702e2) (w 0xbc4bc84cd067e 0x265c4c480290592 0x259402c89670662 0x9cc19e804f0036)) (q (w 0x20c200ec00d0002 0x400483e709fa 0xdc1d14029801a 0xe9c00f402f86f2) (w 0x132423f802f10ba 0x6c02c8029038a 0x3400481cd003a 0x20c41ae8460803f)))))) (q (q (q (q (q (w 0x440c4819110ea 0x10e44c883d90166 0xcf442e83a70892 0x7400d896500b2) (w 0x41398009039a 0x1e02004c00d003e 0x46164842d0c32 0xcdc4af82750001)) (q (w 0x263bc800d0012 0x417e82eb0a89 0x1af4006401b801a 0xa2c4208278803b) (w 0x141c006401f8002 0xbe19a866a8053 0x1c00082770019 0x21c4374400b8016))) (q (q (w 0xfa400640338dda 0xde137800c806b 0x3201dc4ff0019 0x1204006403d84ea) (w 0x11635f800c807f 0x3202bc79f0019 0x2304006405991e6 0x186294800c80bf)) (q (w 0x32033c0b10019 0x20ac0064069938e 0x1ce461800c80df 0x3203ac2eb0019) (w 0x13d400640438086 0x86010800c80f3 0x32012c0250019 0x24a4357400d80aa)))) (q (q (q (w 0x222c1da4055864e 0x1f61b0898080f7 0xd5a03fc9190c45 0x1fc3654081823a) (w 0x20e0bf817d00ff 0xbc0b6816900fd 0x352017c0830d86 0x1fe0b1808900a2)) (q (w 0xe1407d805309d1 0x20416c80550d5e 0x5944ef86c3064e 0x7f429540539232) (w 0x35402081010a8a 0x14408d8141028a 0xcd4047808900fe 0x7f410188568083))) (q (q (w 0x253c194899d0c42 0x1b1c06a811b0d16 0x10403b806d00e2 0x1882020c9190d96) (w 0xe408d894f0652 0x59402980410062 0xc401786528063 0x6040c686ca805f)) (q (w 0xbc31d83350d86 0x19ac0b986868063 0x594017863b0062 0x19ac0bb8686805f) (w 0xcd4017862302ca 0x1b0c0c186868063 0xbc31181650062 0x61c491804a805f))))) (q (q (q (q (w 0xf74361815308ee 0x236400f88b11172 0xc636c802f0032 0x1b3c00f89c511ed) (w 0x54c2a540318062 0x1a9c35440398d86 0x25a2020c06500c6 0x20ca025c0351162)) (q (w 0x11640b7836107ba 0x18ec034804b0032 0x188c40a866b0db2 0x188c02080310332) (w 0x6601886c70332 0x11ca018c90d0061 0x6623b81950032 0x111c0394041802e))) (q (q (w 0x6600c8473089a 0xb14160821b0b39 0x248c48180f50f06 0xc419c86a910ce) (w 0x4d401786890d9a 0x10417888150cd6 0x66c36181990c46 0x133c23b81950c76)) (q (w 0x66431180190daa 0x151417e82788033 0xe6c3b840318516 0x11403380608083) (w 0x7403a805e808b 0x222c21d404b808a 0x151a028c46d08b6 0x159c2d088270072)))) (q (q (q (w 0x1b2c21e802f02b2 0x107405e80e300a2 0xe9c363847f070e 0x12c1b0836510d2) (w 0x164230810d00de 0xbe01a87e90cd6 0x11fc01cc7cf1065 0xbc01a800d0096)) (q (w 0x12c01a80c0805f 0x21a403d807c80a3 0x1b2c23f80390f9e 0x38c075814f0032) (w 0x3402c802f00a2 0x1e01a804b000e 0x1c345800b12d1 0xd40378461009a))) (q (q (w 0x3615d8346800f 0x66000828b04f1 0x15a017c7a506d1 0x6c06b40398f4a) (w 0xa8c13580008037 0xe1c4d1404b8ab2 0xd4030841d015e 0x6c2a9404d8002)) (q (w 0x14e00d860080a3 0x18f200dc01b00b5 0x15636f866d02c2 0x9e0138919131d) (w 0x16842e881a30819 0x1b6c0bc866c80af 0x1664e789910a76 0x16e1a980210455))))))) (q (q (q (q (q (q (w 0x17e1a980210f89 0x15a400682f710d5 0x18e15d804b0b46 0x19619e83f5009d) (w 0x36006804b0b45 0x16e1a181dd00b5 0xf40a7803b11c9 0xde0aa8001006e)) (q (w 0x12e427889d71091 0x255c01b802100be 0xba010c6df0dc6 0x8f43de891100d2) (w 0x215419e804f07ae 0x6e400e40378042 0xd401f8091036e 0x21541fa89a6803b))) (q (q (w 0xdc010833d009e 0x62010c15500b2 0x401bc04d0156 0x1ef40868038807b) (w 0x15a4129886b1222 0x3441e7804b0c4a 0x1b0400a803d122a 0x16a01ec0210dbe)) (q (w 0x12e022801d070e 0x9ac05e81131089 0x12c000804d005a 0xb600382bb02aa) (w 0x25a4025c0d100c5 0x259c01e802d122a 0x18448a402d8042 0x5540168342807b)))) (q (q (q (w 0x256c016c9910042 0x211417b800c80b7 0x4026826b017a 0xefa003c0070576) (w 0x16c00389150096 0x2644016802112ce 0x24003c15500b2 0x1a444048038801b)) (q (w 0x163c406810d00ba 0x41358037122a 0x1c00686c1002a 0x12c01b8914802b) (w 0x259c00a89690002 0x241c301400d801a 0x257430f8179007e 0x5540038779001a))) (q (q (w 0xbbc1584007932e 0x20b419680e90086 0x200c2a3843f029e 0x2444348473003a) (w 0xd40308833109e 0x116448c8838801b 0x41568041005e 0x1a40aa800d08e6)) (q (w 0x192200ac007067a 0x13c122824f1232 0x23340078086803b 0xf44059400f80aa) (w 0x269c1fa800f1232 0x13c00a896710aa 0x1c006833d122a 0x1c431899702aa))))) (q (q (q (q (w 0x122003c01f0012 0x434030400d81da 0x8c2c48538802b 0x118423183dd074a) (w 0x1b7c1b6810d084e 0x1ba400a89150012 0x171a010c33d009e 0xe9431285390036)) (q (w 0x11dc231800f033e 0xcf402780210dc6 0x1a34372810d02aa 0x245400486df06da) (w 0x1c37486f1002a 0x55c02b400f803e 0x5608683490fc6 0x4230803b008d))) (q (q (w 0x240868049000a 0x66449d80b2800b 0x144c8865f0e26 0x14ec19e804f12ce) (w 0x2417d82f70226 0x1c640328752800b 0xb1c0ec401b8012 0x17cc1a38543093a)) (q (w 0x17540d885a90b8a 0x8c2f6857f0bb2 0x1d14015805300a2 0x45408b83cd0d42) (w 0xae30c83468043 0x6f402782490029 0xac16182c7067a 0x1c3c34984b100a2)))) (q (q (q (w 0xe9401087150e22 0x2454230846307ba 0x12403080250026 0xa7408a8117021a) (w 0x5603287448027 0xc39980c30039 0xcf402783f507ae 0x1902001c3a5002a)) (q (w 0x11dc0278011032a 0x1964386833d0962 0x245400187150e22 0x4c230803508c6) (w 0x44c29d810d0036 0x1400482fb05ee 0xe0078079000e 0x194c3ff80d10079))) (q (q (w 0xfc00c40058cc6 0xbe417b8003000a 0xe086800f0226 0x6da002c96b13b5) (w 0xd407680290122 0xdac191400f88fe 0x1ac0078011883a 0x3e01a833d009e)) (q (w 0x3a009c199029d 0x3e00486df010a 0x134c3c587d1092d 0x15a42f886eb09ae) (w 0x13c035815b0906 0x3c48a836d067a 0x5637480090dbe 0x134c0d885af0a79)))))) (q (q (q (w 0x120c2b485f10066 0xdb400a800502b6 0x1ba436f800f122a 0x1600481550de2) (w 0x3601a800d0021 0x18bc00680131321 0x259c42a83d70486 0xcf4027853b02aa)) (q (w 0x360048085006a 0x34007c06b10a9 0x3619e804f0012 0x461c682f50691) (w 0x9c2a1889f0045 0x18bc4b3897910aa 0x17142d080110486 0x15a42b585670ba6))) (q (q (w 0x14ec004800702b6 0x3c48a833d009e 0x2419e804f001a 0x1c03c8003000a) (w 0xaec2c78914800b 0x44b4804504d6 0xc002847f12ce 0x2642001c997000e)) (q (w 0xc431800302f2 0xcc400f4003932e 0x1400188aa800b 0xe00b801f067e) (w 0x1d40014005866e 0xe0058002800f 0xc00080070061 0xa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h40 h59 h61 h95 h97 h109 h110 h117 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1009 82),(R u98 Z2152 98),Z3829⟩,⟨Z347,(R u18 Z1293 18),(R (R Z2539 u97 97) u117 117),Z3977⟩,⟨Z612,Z1479,(R (R Z2959 u123 123) u125 125),Z4076⟩,⟨Z796,Z1789,Z3517,Z796⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1113 82),Z2224,Z3900⟩,⟨(R u1 Z426 1),(R (R Z1363 u31 31) u59 59),Z2624,Z4009⟩,⟨Z650,(R u126 Z1539 126),(R (R Z3092 u59 59) u64 64),Z4118⟩,⟨Z822,(R u98 Z1841 98),Z3614,Z822⟩⟩,⟨⟨(R u1 Z206 1),Z1187,Z2257,Z3928⟩,⟨Z518,Z1406,Z2690,Z4034⟩,⟨Z702,(R u127 (R u95 Z1599 95) 127),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),Z4150⟩,⟨(R u82 Z902 82),(R (R Z2006 u104 104) u111 111),Z3680,(R u82 Z902 82)⟩⟩,⟨⟨Z308,Z1228,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3958⟩,⟨Z546,Z1438,(R u126 Z2799 126),Z4054⟩,⟨(R u95 Z767 95),(R u98 Z1735 98),Z3434,(R u95 Z767 95)⟩,⟨Z952,(R u109 Z2091 109),Z3760,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,Z2170,Z3849⟩,⟨(R Z401 u104 104),(R u82 Z1316 82),(R u98 (R u82 Z2577 82) 98),Z3983⟩,⟨Z616,Z1501,Z2965,Z4097⟩,⟨Z808,(R Z1794 u97 97),Z3543,Z808⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1121 82),Z2230,Z3906⟩,⟨(R u65 Z443 65),(R u95 Z1368 95),(R Z2644 u123 123),Z4017⟩,⟨(R u109 Z657 109),(R u126 Z1545 126),Z3112,Z4122⟩,⟨Z827,(R u109 Z1887 109),Z3619,Z827⟩⟩,⟨⟨(R u65 Z231 65),Z1197,Z2262,Z3936⟩,⟨Z525,Z1413,Z2695,Z4039⟩,⟨Z714,(R (R Z1630 u31 31) u64 64),Z3317,Z4156⟩,⟨(R u82 Z909 82),(R u40 Z2013 40),Z3690,(R u82 Z909 82)⟩⟩,⟨⟨Z317,Z1233,Z2344,Z3963⟩,⟨Z554,Z1442,Z2898,Z4059⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3463,Z779⟩,⟨Z964,(R u109 Z2102 109),Z3771,Z964⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1048,(R (R Z2196 u47 47) u59 59),Z3861⟩,⟨(R Z405 u104 104),(R u82 Z1328 82),Z2594,Z3988⟩,⟨Z620,(R Z1525 u62 62),(R u126 Z2997 126),Z4108⟩,⟨Z814,(R u40 (R u34 Z1800 34) 40),Z3561,Z814⟩⟩,⟨⟨Z172,(R (R Z1151 u31 31) u55 55),Z2240,Z3914⟩,⟨(R u65 Z450 65),(R Z1391 u123 123),Z2652,Z4023⟩,⟨(R u109 Z664 109),(R u127 (R u95 Z1586 95) 127),(R (R Z3120 u123 123) u128 128),(R Z4136 u117 117)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u34 Z1916 34) 40),Z3635,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z275,Z1214,Z2268,Z3943⟩,⟨Z531,Z1427,(R u61 Z2709 61),Z4044⟩,⟨(R Z721 u110 110),(R u95 Z1637 95),Z3324,Z4162⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 Z2021 40),Z3716,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z331,Z1271,(R (R Z2458 u47 47) u64 64),Z3967⟩,⟨Z588,Z1447,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4063⟩,⟨Z783,Z1769,Z3488,Z783⟩,⟨(R u18 Z972 18),(R Z2114 u97 97),Z3787,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1076,(R (R Z2219 u111 111) u123 123),Z3870⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R (R Z2616 u55 55) u59 59),Z3999⟩,⟨(R Z643 u45 45),Z1534,(R u126 Z3010 126),Z4112⟩,⟨Z818,(R u34 Z1813 34),Z3579,Z818⟩⟩,⟨⟨Z184,(R u95 Z1160 95),Z2253,Z3922⟩,⟨Z498,Z1400,Z2680,(R Z4029 u117 117)⟩,⟨Z678,(R u127 (R u95 Z1594 95) 127),(R u63 (R u61 Z3137 61) 63),(R Z4143 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,Z3642,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1224,Z2273,Z3949⟩,⟨Z542,Z1432,(R Z2723 u55 55),Z4048⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z3333,(R (R Z747 u31 31) u47 47)⟩,⟨Z938,(R u40 Z2031 40),Z3724,Z938⟩⟩,⟨⟨Z341,Z1282,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3973⟩,⟨Z598,(R u61 Z1466 61),(R u61 Z2919 61),Z4070⟩,⟨Z787,Z1779,Z3495,Z787⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3799,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1011 82),(R u98 Z2157 98),Z3830⟩,⟨Z382,(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3978⟩,⟨Z613,(R u95 Z1485 95),(R (R Z2960 u123 123) u125 125),Z4077⟩,⟨Z797,Z1790,Z3536,Z797⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1114 82),Z2226,Z3901⟩,⟨(R u65 Z434 65),(R (R Z1364 u31 31) u59 59),Z2636,Z4011⟩,⟨(R u109 Z651 109),Z1540,(R (R Z3093 u59 59) u64 64),(R Z4119 u117 117)⟩,⟨Z823,(R Z1850 u104 104),Z3616,Z823⟩⟩,⟨⟨(R u1 Z211 1),Z1190,Z2258,Z3929⟩,⟨Z519,Z1407,Z2691,Z4035⟩,⟨Z703,(R u95 Z1600 95),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4153 u117 117)⟩,⟨(R u82 Z903 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3683,(R u82 Z903 82)⟩⟩,⟨⟨Z309,Z1229,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3959⟩,⟨Z547,Z1439,(R Z2802 u117 117),Z4056⟩,⟨(R Z772 u111 111),(R u98 Z1736 98),Z3439,(R Z772 u111 111)⟩,⟨Z953,Z2093,Z3762,Z953⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1027,(R (R Z2191 u47 47) u59 59),Z3854⟩,⟨(R Z402 u104 104),(R u82 Z1319 82),(R u98 (R u82 Z2583 82) 98),Z3984⟩,⟨Z617,Z1503,Z2981,Z4103⟩,⟨Z810,(R Z1795 u97 97),Z3553,Z810⟩⟩,⟨⟨(R u65 Z129 65),Z1126,Z2231,Z3907⟩,⟨(R u65 Z446 65),(R u95 Z1372 95),(R (R Z2645 u119 119) u123 123),Z4018⟩,⟨(R u109 Z659 109),(R u126 Z1546 126),Z3113,Z4133⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z1893 109),Z3620,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1199,Z2265,Z3937⟩,⟨Z528,Z1423,Z2696,Z4041⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z3318,(R Z4158 u117 117)⟩,⟨(R u82 Z910 82),(R u40 Z2016 40),Z3697,(R u82 Z910 82)⟩⟩,⟨⟨Z320,Z1235,(R (R Z2354 u45 45) u62 62),Z3964⟩,⟨Z556,Z1443,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4060 u117 117)⟩,⟨Z780,Z1746,Z3464,Z780⟩,⟨Z966,(R u109 Z2103 109),Z3773,Z966⟩⟩⟩,⟨⟨⟨Z88,Z1057,Z2211,Z3864⟩,⟨Z406,(R u82 Z1329 82),Z2597,Z3993⟩,⟨Z621,(R u126 Z1530 126),(R u126 Z2998 126),(R Z4109 u117 117)⟩,⟨Z815,(R u34 Z1802 34),Z3572,Z815⟩⟩,⟨⟨Z174,(R (R Z1153 u31 31) u55 55),Z2242,Z3915⟩,⟨(R u65 Z452 65),Z1394,Z2670,Z4025⟩,⟨Z665,(R u127 (R u95 Z1588 95) 127),(R (R Z3122 u123 123) u128 128),Z4137⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),Z3637,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z287,Z1218,Z2269,Z3944⟩,⟨Z532,Z1428,(R u61 Z2717 61),(R Z4045 u117 117)⟩,⟨(R Z723 u110 110),(R u95 Z1640 95),Z3325,Z4163⟩,⟨Z917,(R u40 Z2026 40),Z3719,Z917⟩⟩,⟨⟨Z332,Z1274,(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3969⟩,⟨Z590,(R u61 Z1454 61),(R (R Z2911 u104 104) u128 128),Z4065⟩,⟨Z784,Z1770,Z3489,Z784⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),Z3789,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1081 18),(R (R Z2221 u111 111) u123 123),Z3881⟩,⟨(R u1 Z421 1),Z1337,(R (R Z2619 u55 55) u59 59),Z4000⟩,⟨Z645,(R u126 Z1535 126),Z3015,Z4115⟩,⟨Z819,(R u98 Z1827 98),Z3601,Z819⟩⟩,⟨⟨Z187,(R Z1178 u119 119),Z2254,Z3923⟩,⟨(R Z510 u66 66),Z1401,Z2681,Z4030⟩,⟨Z690,(R u127 (R u95 Z1595 95) 127),(R u63 (R u61 Z3139 61) 63),(R Z4144 u117 117)⟩,⟨(R u18 Z887 18),(R u40 Z1965 40),Z3644,(R u18 Z887 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1225,Z2275,Z3950⟩,⟨Z543,Z1433,Z2753,Z4050⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),Z3335,(R (R Z748 u31 31) u47 47)⟩,⟨Z940,(R u40 Z2034 40),Z3745,Z940⟩⟩,⟨⟨Z344,Z1285,Z2488,Z3974⟩,⟨Z605,(R u61 Z1467 61),Z2946,Z4071⟩,⟨Z789,Z1780,Z3496,Z789⟩,⟨(R u82 Z1000 82),(R u34 Z2137 34),Z3809,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1012 82),(R u98 Z2158 98),Z3832⟩,⟨Z391,(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3979⟩,⟨Z614,(R Z1498 u125 125),(R (R Z2961 u123 123) u125 125),Z4081⟩,⟨Z804,Z1791,Z3540,Z804⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1115 82),Z2228,Z3902⟩,⟨(R u65 Z437 65),(R (R Z1366 u31 31) u59 59),(R (R Z2641 u119 119) u123 123),Z4012⟩,⟨(R u109 Z653 109),(R u126 Z1541 126),(R (R Z3094 u59 59) u64 64),Z4120⟩,⟨Z824,Z1852,Z3617,Z824⟩⟩,⟨⟨(R u65 Z221 65),Z1191,Z2259,Z3931⟩,⟨Z522,Z1411,Z2692,Z4036⟩,⟨Z705,Z1606,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z4154⟩,⟨(R u82 Z906 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3684,(R u82 Z906 82)⟩⟩,⟨⟨Z310,Z1230,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3961⟩,⟨Z548,Z1440,Z2859,Z4057⟩,⟨Z777,(R u98 Z1739 98),Z3445,Z777⟩,⟨Z961,(R u109 Z2096 109),Z3763,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1038,(R (R Z2193 u47 47) u59 59),Z3858⟩,⟨(R Z403 u104 104),(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),Z3985⟩,⟨Z618,Z1512,(R Z2990 u62 62),Z4105⟩,⟨Z812,(R Z1796 u97 97),Z3559,Z812⟩⟩,⟨⟨(R u65 Z130 65),Z1129,Z2233,Z3909⟩,⟨(R u65 Z447 65),(R u95 Z1378 95),(R (R Z2646 u119 119) u123 123),Z4019⟩,⟨(R u109 Z660 109),Z1547,(R (R Z3118 u123 123) u128 128),Z4134⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1901 u97 97) u117 117),Z3632,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1200,Z2266,Z3938⟩,⟨Z529,Z1424,Z2697,Z4042⟩,⟨(R Z719 u110 110),(R u95 Z1633 95),Z3319,(R Z4159 u117 117)⟩,⟨(R u82 Z912 82),(R u40 Z2019 40),Z3703,(R u82 Z912 82)⟩⟩,⟨⟨Z328,Z1260,Z2435,Z3965⟩,⟨Z558,Z1445,(R (R Z2907 u119 119) u128 128),Z4061⟩,⟨Z781,Z1763,Z3465,Z781⟩,⟨Z970,Z2106,Z3774,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1072 u117 117),(R (R Z2217 u111 111) u123 123),Z3866⟩,⟨(R u1 Z411 1),(R u82 Z1331 82),Z2604,Z3995⟩,⟨Z630,Z1532,(R u126 Z3003 126),Z4110⟩,⟨Z816,(R u34 Z1803 34),Z3575,Z816⟩⟩,⟨⟨Z175,(R (R Z1154 u31 31) u55 55),Z2250,Z3916⟩,⟨Z486,Z1395,Z2678,Z4027⟩,⟨Z671,(R u127 (R u95 Z1589 95) 127),(R Z3123 u128 128),Z4138⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1938 98),Z3639,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z288,Z1222,Z2270,Z3945⟩,⟨Z539,Z1429,(R u61 Z2718 61),Z4046⟩,⟨Z724,Z1643,Z3327,Z4165⟩,⟨Z922,(R u40 Z2028 40),Z3721,Z922⟩⟩,⟨⟨Z333,Z1277,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3970⟩,⟨Z593,(R u61 Z1456 61),Z2912,Z4067⟩,⟨Z785,Z1777,Z3491,Z785⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),Z3792,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1087 18),(R (R Z2222 u111 111) u123 123),Z3896⟩,⟨(R u1 Z423 1),Z1341,(R (R Z2620 u55 55) u59 59),(R Z4007 u117 117)⟩,⟨Z646,(R u126 Z1536 126),Z3071,Z4116⟩,⟨Z820,(R u98 Z1828 98),Z3602,Z820⟩⟩,⟨⟨Z194,Z1182,Z2255,Z3924⟩,⟨Z512,Z1403,Z2682,Z4031⟩,⟨Z698,(R u127 (R u95 Z1597 95) 127),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4147⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),Z3649,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z300,Z1226,(R u109 Z2320 109),Z3952⟩,⟨Z544,Z1436,(R u126 Z2793 126),Z4051⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z3337,(R (R Z749 u31 31) u47 47)⟩,⟨Z950,Z2064,Z3756,Z950⟩⟩,⟨⟨Z345,Z1286,Z2513,Z3975⟩,⟨Z606,(R u95 Z1474 95),Z2947,Z4072⟩,⟨Z791,Z1781,Z3500,Z791⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),Z3823,(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1021,(R u98 Z2163 98),Z3848⟩,⟨Z400,(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),Z3982⟩,⟨Z615,Z1500,(R (R Z2964 u123 123) u125 125),(R Z4093 u117 117)⟩,⟨Z807,Z1792,Z3542,Z807⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1120 82),Z2229,Z3903⟩,⟨(R u65 Z441 65),(R (R Z1367 u31 31) u59 59),(R (R Z2642 u119 119) u123 123),Z4014⟩,⟨(R u109 Z654 109),(R u126 Z1542 126),(R (R Z3096 u59 59) u64 64),Z4121⟩,⟨Z826,(R u109 Z1880 109),Z3618,Z826⟩⟩,⟨⟨(R u65 Z227 65),Z1192,Z2261,(R Z3935 u117 117)⟩,⟨Z524,Z1412,Z2693,Z4038⟩,⟨Z709,(R (R Z1629 u31 31) u64 64),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z4155⟩,⟨(R u82 Z907 82),(R (R Z2010 u111 111) u119 119),Z3688,(R u82 Z907 82)⟩⟩,⟨⟨Z314,Z1232,Z2342,Z3962⟩,⟨Z551,Z1441,(R (R Z2881 u55 55) u64 64),Z4058⟩,⟨Z778,(R u98 Z1742 98),Z3460,Z778⟩,⟨Z963,(R u109 Z2097 109),Z3764,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1039,(R (R Z2195 u47 47) u59 59),Z3860⟩,⟨(R Z404 u104 104),(R u82 Z1325 82),(R u98 (R u82 Z2587 82) 98),Z3986⟩,⟨Z619,Z1514,(R u126 Z2992 126),Z4106⟩,⟨Z813,Z1799,Z3560,Z813⟩⟩,⟨⟨Z139,Z1135,Z2235,(R Z3913 u117 117)⟩,⟨(R u65 Z449 65),(R u95 Z1384 95),Z2647,Z4022⟩,⟨(R u109 Z663 109),(R u127 (R u95 Z1583 95) 127),(R (R Z3119 u123 123) u128 128),Z4135⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z3633,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1202,Z2267,Z3940⟩,⟨Z530,Z1426,Z2699,Z4043⟩,⟨(R Z720 u110 110),(R u95 Z1634 95),Z3321,(R Z4160 u117 117)⟩,⟨(R u82 Z914 82),(R u40 Z2020 40),Z3706,(R u82 Z914 82)⟩⟩,⟨⟨Z330,Z1265,(R u40 Z2450 40),Z3966⟩,⟨Z564,Z1446,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4062⟩,⟨Z782,Z1768,Z3467,Z782⟩,⟨(R u18 Z971 18),(R u109 Z2109 109),Z3784,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1075 u117 117),(R Z2218 u111 111),Z3868⟩,⟨(R u1 Z414 1),(R u82 Z1332 82),(R (R Z2615 u55 55) u59 59),Z3996⟩,⟨Z632,(R u126 Z1533 126),(R u126 Z3004 126),Z4111⟩,⟨Z817,(R u40 (R u34 Z1811 34) 40),Z3578,Z817⟩⟩,⟨⟨Z176,(R (R Z1155 u31 31) u55 55),Z2252,Z3919⟩,⟨Z497,Z1399,Z2679,Z4028⟩,⟨Z677,(R u127 (R u95 Z1592 95) 127),(R u63 (R u61 Z3135 61) 63),Z4139⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),Z3641,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1223,Z2271,Z3946⟩,⟨Z541,Z1430,(R u61 Z2720 61),Z4047⟩,⟨Z735,(R Z1658 u128 128),Z3328,Z735⟩,⟨Z935,(R u40 Z2029 40),Z3722,Z935⟩⟩,⟨⟨Z335,Z1280,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3972⟩,⟨Z594,(R u61 Z1457 61),(R u61 Z2918 61),Z4068⟩,⟨Z786,Z1778,Z3493,Z786⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),Z3794,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1109 82),Z2223,Z3897⟩,⟨(R u1 Z424 1),Z1349,Z2623,(R Z4008 u117 117)⟩,⟨(R u109 Z648 109),Z1538,Z3091,Z4117⟩,⟨Z821,(R u98 Z1839 98),Z3613,Z821⟩⟩,⟨⟨(R u1 Z205 1),Z1184,Z2256,Z3925⟩,⟨Z513,Z1404,Z2683,Z4032⟩,⟨Z700,(R u127 (R u95 Z1598 95) 127),(R u126 Z3221 126),Z4148⟩,⟨(R u82 Z901 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3651,(R u82 Z901 82)⟩⟩,⟨⟨Z305,Z1227,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),(R Z3956 u117 117)⟩,⟨Z545,Z1437,(R u126 Z2794 126),Z4053⟩,⟨(R u95 Z753 95),(R u34 (R Z1729 u2 2) 34),Z3339,(R u95 Z753 95)⟩,⟨Z951,(R Z2089 u45 45),Z3758,Z951⟩⟩,⟨⟨Z346,Z1287,(R (R Z2537 u97 97) u117 117),(R Z3976 u117 117)⟩,⟨Z610,(R u95 Z1476 95),Z2948,(R Z4074 u117 117)⟩,⟨Z793,Z1782,Z3505,Z793⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3828,(R u82 Z1008 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
