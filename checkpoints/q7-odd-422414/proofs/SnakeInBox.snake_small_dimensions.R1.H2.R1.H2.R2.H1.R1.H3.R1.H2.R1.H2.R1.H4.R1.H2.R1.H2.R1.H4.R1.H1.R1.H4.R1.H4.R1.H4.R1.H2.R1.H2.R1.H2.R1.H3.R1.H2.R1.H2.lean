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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369355310) (lf 90119) (lf 90119)) (lf 106113677861009) (lf 1441187618913386528) (lf 16712114419)) (node (node (lf 43432789811215) (lf 133055940280416) (lf 43432789811215) (lf 43432789811215)) (lf 10994466657705893576714) (lf 129756131049612) (lf 3309863)) (node (lf 47832446984211) (lf 132504104607889) (lf 66526426882121) (lf 3359079)) (node (lf 33537051025429) (lf 106115288719513) (lf 66527500754985) (lf 133051108442136))) (node (node (node (lf 9597689991) (lf 136351656640566) (lf 9597689991) (lf 9597689991)) (lf 1384611) (lf 1876173) (lf 136905641107641)) (node (lf 113810124972175) (lf 7315365933) (lf 7584096273) (lf 3424567)) (node (lf 118208171532435) (lf 133603213615283) (lf 136903762026649) (lf 3309941)) (node (lf 846764701413179532) (lf 3959840811) (lf 9150634525732254580904) (lf 136349911810076))) (node (node (node (lf 92919001391241) (lf 12885729344) (lf 92919001391241) (lf 92919001391241)) (lf 88858040197222780681601030) (lf 127007486173319) (lf 3195139)) (node (lf 792721505079361672) (lf 1360113478899384334) (lf 1089988771796639890) (lf 3178821)) (node (lf 119307817394325) (lf 12416622771) (lf 53332555702301) (lf 85771570872336)) (node (lf 18144022470681) (lf 35738222026781) (lf 1941709) (lf 136350046027806))) (node (node (node (lf 11476787339) (lf 15369617486) (lf 11476787339) (lf 11476787339)) (lf 3825606697) (lf 1486229663507824650) (lf 3522841)) (node (lf 14161240211) (lf 62125695688721) (lf 1540278906820018198) (lf 3424599)) (node (lf 10404224881745549475850) (lf 1396146124410372118) (lf 1908965) (lf 85772107743256)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 7852679219) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 8265006124671624773784) (lf 12953460897) (lf 16712114389)) (node (node (lf 43433863536651) (lf 16107044965) (lf 43433863536651) (lf 43433863536651)) (lf 12550774955) (lf 13893189774) (lf 3359023)) (node (lf 47832446984199) (lf 8855301943827497287824) (lf 66526963769369) (lf 3539303)) (node (lf 85837127663781805736280076) (lf 136902151184565) (lf 108807751488355205353373736) (lf 95667980976156))) (node (node (node (lf 11208351879) (lf 117660227125306) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 56630687899719) (lf 136904768684216)) (node (lf 113810124955783) (lf 11611234445) (lf 63227757748243) (lf 3359035)) (node (lf 118209782210711) (lf 8929061901273753084066) (lf 136903761928345) (lf 3424633)) (node (lf 18144022421519) (lf 12685107379) (lf 15906463915) (lf 100066161770526))) (node (node (node (lf 900812294115631238) (lf 133053792796736) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005338443943) (lf 1035945575462789254) (lf 3326211)) (node (lf 1812127763) (lf 96218744414351) (lf 6241820693) (lf 3342663)) (node (lf 119309428007049) (lf 12685090997) (lf 1843416) (lf 100065222246416)) (node (lf 18144022437905) (lf 103916399665309) (lf 1974385) (lf 12215148598))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 12416524455) (lf 13758980235) (lf 3359007)) (node (lf 86321931657363) (lf 62126769446929) (lf 118761685926086) (lf 3244381)) (node (lf 102814874558611) (lf 66524279136309) (lf 1612345848116297798) (lf 95667712540696)) (node (lf 88521357631633) (lf 1581215) (lf 134706483716307) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 113261912113206) (lf 1335443) (lf 1335443)) (lf 417827) (lf 614467) (lf 2039929)) (node (node (lf 43433863667727) (lf 16643981413) (lf 43433863667727) (lf 43433863667727)) (lf 12550758539) (lf 7583948877) (lf 3506479)) (node (lf 118207768879251) (lf 63225610018867) (lf 123709622509769) (lf 3244397)) (node (lf 103914386186381) (lf 136902151184537) (lf 136904835915977) (lf 10469531676))) (node (node (node (lf 13356032135) (lf 126456320278586) (lf 13356032135) (lf 13356032135)) (lf 1876149) (lf 98530627489893313900199942) (lf 1999084)) (node (lf 7600842271574514024582) (lf 15906250925) (lf 133605092925651) (lf 3350935)) (node (lf 7896026205551422750854) (lf 1482805) (lf 9150593986187708924056) (lf 3187075)) (node (lf 1288047087694594062) (lf 103916399583387) (lf 15839346858) (lf 113260301500446))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 127005875298439) (lf 7047159881) (lf 3514795)) (node (lf 82814444134824463330082835) (lf 1450033) (lf 14295916693) (lf 3440975)) (node (lf 7969822190145161576584) (lf 16443154581) (lf 1859683) (lf 113259361976336)) (node (lf 53328528793617) (lf 12685107357) (lf 16175169768) (lf 12886237248))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 11879653513) (lf 13893197963) (lf 3522847)) (node (lf 954862087519248530) (lf 132504104607919) (lf 118761685827734) (lf 3490145)) (node (lf 12550643867) (lf 66524279136297) (lf 128108608643271) (lf 10201096216)) (node (lf 123705863954577) (lf 1499311) (lf 134156727894226) (lf 100067235512366)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 1466531) (lf 1679561) (lf 1693419988130136120)) (node (node (lf 113809185431691) (lf 136354877866086) (lf 113809185431691) (lf 113809185431691)) (lf 4094009387) (lf 6510206993) (lf 3309875)) (node (lf 100615582834823) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3457393)) (node (lf 720662262378037388) (lf 33539064487963) (lf 132506789159081) (lf 15369207836))) (node (node (node (lf 110510650499207) (lf 12885450816) (lf 110510650499207) (lf 110510650499207)) (lf 56628540153895) (lf 118210990497927) (lf 16376496316)) (node (lf 6493974569610265067656) (lf 1433647) (lf 16309215443) (lf 3473729)) (node (lf 84122774184073) (lf 4094107701) (lf 1654938) (lf 3342715)) (node (lf 10805829787) (lf 846779546229620890) (lf 1639370194458083372) (lf 15369224222))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 8486322021408760414342) (lf 15638143177) (lf 3178773)) (node (lf 10403111059) (lf 35737416622121) (lf 47834326425623) (lf 3244369)) (node (lf 17044376608779) (lf 30239992635415) (lf 827491) (lf 126453501706256)) (node (lf 53328528777241) (lf 12953559213) (lf 132506990739632) (lf 14362001443))) (node (node (node (lf 918828891648401546) (lf 15033213024) (lf 918828891648401546) (lf 918828891648401546)) (lf 8560118009301034123400) (lf 893005) (lf 3260709)) (node (lf 47830836387863) (lf 132503030833297) (lf 66526426882133) (lf 3228003)) (node (lf 12550627475) (lf 35737953443865) (lf 127558852591782) (lf 10201374744)) (node (lf 123705863938201) (lf 1581121) (lf 133605831098546) (lf 113261375242286))))) (node (node (node (node (node (lf 155659) (lf 126455514972206) (lf 155659) (lf 155659)) (lf 123705863905425) (lf 1441187618644951072) (lf 136905641320629)) (node (node (lf 43433863553039) (lf 136354475212896) (lf 43433863553039) (lf 43433863553039)) (lf 10994520700901422022666) (lf 1695823) (lf 3162411)) (node (lf 30238650327047) (lf 7084346957107568115856) (lf 66526426882073) (lf 3424615)) (node (lf 51131384569883) (lf 101717107875993) (lf 66528037642281) (lf 136349643374616))) (node (node (node (lf 10134560903) (lf 105565599039546) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 1876181) (lf 136905574121688)) (node (lf 113811198713999) (lf 90673421238059478307651596) (lf 12396644405983100600336) (lf 3473719)) (node (lf 118209782145171) (lf 133602945163411) (lf 136904298930377) (lf 3342709)) (node (lf 1302559) (lf 3959840795) (lf 9150666052578913616040) (lf 10603487262))) (node (node (node (lf 110511187435657) (lf 15369502784) (lf 110511187435657) (lf 110511187435657)) (lf 88859811120682653817520134) (lf 127008023044231) (lf 3227907)) (node (lf 1204243) (lf 1360112928808026126) (lf 5973385299) (lf 3227973)) (node (lf 101715094446217) (lf 12685058227) (lf 1567303803253391388) (lf 86871082516496)) (node (lf 18144022470673) (lf 35738221912093) (lf 1941677) (lf 11677319203))) (node (node (node (lf 13624270987) (lf 126457662455886) (lf 13624270987) (lf 13624270987)) (lf 7046832169) (lf 13893214411) (lf 3244315)) (node (lf 14161436819) (lf 62126769446957) (lf 119311441748167) (lf 3473751)) (node (lf 87421711769747) (lf 828762948696850582) (lf 1941733) (lf 86871619387416)) (node (lf 53328528744465) (lf 1581243) (lf 64329148424243) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 8265006124671624773776) (lf 106115557171377) (lf 16712114357)) (node (node (lf 25840603750407) (lf 16108003440) (lf 25840603750407) (lf 25840603750407)) (lf 11611234443) (lf 13893157006) (lf 3408175)) (node (lf 84023517438318590189256710) (lf 8855301943827363070096) (lf 123709622509781) (lf 3211625)) (node (lf 103914654638235) (lf 136901614280857) (lf 136905372803303) (lf 100066027552796))) (node (node (node (lf 13355835527) (lf 123157785346106) (lf 13355835527) (lf 13355835527)) (lf 1876137) (lf 56630687948871) (lf 942139)) (node (lf 113811198697607) (lf 15906218155) (lf 12470512451469814947906) (lf 3391803)) (node (lf 118209782145159) (lf 8929043885775664726162) (lf 9150593986187843240136) (lf 3449251)) (node (lf 17044242358287) (lf 12685107371) (lf 15235375275) (lf 102265185058846))) (node (node (node (lf 1138699) (lf 136352327729216) (lf 1138699) (lf 1138699)) (lf 127005875314855) (lf 1035945575865442438) (lf 3350935)) (node (lf 3422740499) (lf 11745452175) (lf 7852433429) (lf 3244363)) (node (lf 6789122479188201341064) (lf 12416622741) (lf 15101264032) (lf 102264245534736)) (node (lf 35736342749209) (lf 12685107381) (lf 7584161841) (lf 12482723875))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 11342766217) (lf 13758980235) (lf 3440927)) (node (lf 117108257235091) (lf 132503030849709) (lf 972895731106496662) (lf 3318163)) (node (lf 10537361555) (lf 35737953558569) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 123705863954589) (lf 1532087) (lf 134706483716275) (lf 16241680498)))) (node (node (node (node (lf 89070240874630) (lf 117659958689846) (lf 89070240874630) (lf 89070240874630)) (lf 811043) (lf 680003) (lf 66527500640313)) (node (node (lf 81605370651179753903570950) (lf 16644874360) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 6862972516324592599178) (lf 6510207049) (lf 3522863)) (node (lf 87421443301511) (lf 32439284424723) (lf 136904298930391) (lf 3285391)) (node (lf 103914654638229) (lf 136901614182553) (lf 136904835915945) (lf 113260167282716))) (node (node (node (lf 7305658333200028598407) (lf 131953878499386) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631073954) (lf 118211393167559) (lf 16376496316)) (node (lf 1187857) (lf 12684992653) (lf 118211795902611) (lf 3375425)) (node (lf 1253401) (lf 3825639475) (lf 14161633435) (lf 3219847)) (node (lf 1288047087694561294) (lf 12550824107) (lf 129757540335786) (lf 117658348077086))) (node (node (node (lf 5033385995) (lf 15435874371) (lf 5033385995) (lf 5033385995)) (lf 6715398561535624495238) (lf 14564270279) (lf 3547567)) (node (lf 10134659219) (lf 35737416622125) (lf 16443449557) (lf 3457359)) (node (lf 7969822190145161560200) (lf 9002857885867424759956) (lf 13060808269526108487714) (lf 117657408552976)) (node (lf 53330676293663) (lf 106115557138589) (lf 132506990739632) (lf 1335363))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 15637815465) (lf 1663115) (lf 3178789)) (node (lf 1237015) (lf 132503030849681) (lf 118211594469526) (lf 3514795)) (node (lf 10671579283) (lf 66524279136281) (lf 128108608413863) (lf 113259898847256)) (node (lf 123708011454623) (lf 1499295) (lf 134156727894194) (lf 102266258800686)))) (node (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 1859747) (lf 1745097) (lf 1693419987324829752)) (node (node (lf 87420906365063) (lf 133057014022256) (lf 87420906365063) (lf 87420906365063)) (lf 3020251149) (lf 7583948817) (lf 3326259)) (node (lf 118207768879239) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3482023)) (node (lf 846764701413228692) (lf 4094124083) (lf 136904835670185) (lf 126454307012636))) (node (node (node (lf 92919001325703) (lf 113262583201856) (lf 92919001325703) (lf 92919001325703)) (lf 30239724199943) (lf 127007083520135) (lf 16376496316)) (node (lf 720655664502898824) (lf 25841409253391) (lf 14430134419) (lf 3506497)) (node (lf 101715094462613) (lf 7852204085) (lf 14094516378) (lf 3416479)) (node (lf 10671579279) (lf 1548349) (lf 1974509) (lf 126454441230366))) (node (node (node (lf 11476770955) (lf 117661569302606) (lf 11476770955) (lf 11476770955)) (lf 8486322024707295297670) (lf 15638012041) (lf 3162391)) (node (lf 12013723795) (lf 62125695688745) (lf 1540279456911474758) (lf 3293523)) (node (lf 32437673631771) (lf 1396146674501828646) (lf 860261) (lf 131951059927056)) (node (lf 35736342732817) (lf 12953559197) (lf 1990771) (lf 14362632278))) (node (node (node (lf 918828892453707914) (lf 15369764960) (lf 918828892453707914) (lf 918828892453707914)) (lf 1400875) (lf 15906480331) (lf 3309861)) (node (lf 47832447000599) (lf 106114751733905) (lf 53332287348809) (lf 3260771)) (node (lf 12550627467) (lf 66524816023593) (lf 127008761233574) (lf 15369175064)) (node (lf 106113677893777) (lf 35738222010417) (lf 2007157) (lf 117659421818926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454617) (lf 12953559225) (lf 16443662549)) (node (node (lf 25840603750411) (lf 15435874405) (lf 25840603750411) (lf 25840603750411)) (lf 11745468587) (lf 1504245711217672206) (lf 3309867)) (node (lf 47830836371463) (lf 8855301943827497320616) (lf 66526963769429) (lf 3457383)) (node (lf 51131384569877) (lf 136901614297257) (lf 108807456308923179341512744) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 12482797626) (lf 13355786375) (lf 13355786375)) (lf 1482915) (lf 125358554317000) (lf 136905574121656)) (node (lf 113810124955787) (lf 11879686315) (lf 1728595) (lf 3506487)) (node (lf 100615985488007) (lf 133603213598867) (lf 123709622395033) (lf 3252619)) (node (lf 18144022454295) (lf 3959775259) (lf 15906660555) (lf 10940039198))) (node (node (node (lf 110512261177481) (lf 126456722931776) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 963883583378350214) (lf 3285391)) (node (lf 1812111379) (lf 11879702699) (lf 6241820755) (lf 3293509)) (node (lf 119307280490633) (lf 12148170901) (lf 1843297) (lf 10939924496)) (node (lf 35736342749213) (lf 11658617006051033448476) (lf 16175177933) (lf 11678277678))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 7046897705) (lf 13893214411) (lf 3326235)) (node (lf 7748434236364146507923) (lf 35737416572945) (lf 119311441748119) (lf 3490135)) (node (lf 87421711769739) (lf 1515577) (lf 2007269) (lf 10200834072)) (node (lf 53330676293657) (lf 1581239) (lf 7718330419) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 319523) (lf 869298094524989600) (lf 16443416757)) (node (node (lf 43432789794823) (lf 16241279077) (lf 43432789794823) (lf 43432789794823)) (lf 12550791339) (lf 113813011087502) (lf 3440943)) (node (lf 87421443301523) (lf 1466419) (lf 136903762043093) (lf 3309929)) (node (lf 86322065875085) (lf 106115288604825) (lf 132506789404873) (lf 102265050841116))) (node (node (node (lf 11208417415) (lf 12483076154) (lf 11208417415) (lf 11208417415)) (lf 1482925) (lf 47834057990151) (lf 25368084538)) (node (lf 113811198828687) (lf 12685025453) (lf 12470512450370236071954) (lf 3522875)) (node (lf 6715326495144419672198) (lf 8929061900174174208146) (lf 8265118743802991411352) (lf 3506553)) (node (lf 10551681742394114621454) (lf 12685107355) (lf 15839543498) (lf 105563719991326))) (node (node (node (lf 1812062219) (lf 13825065027) (lf 1812062219) (lf 1812062219)) (lf 127004935774343) (lf 1646665) (lf 3449251)) (node (lf 3422773267) (lf 11745419407) (lf 14564368595) (lf 3342667)) (node (lf 7969714099905612644488) (lf 16443187381) (lf 1843360) (lf 105562780467216)) (node (lf 53328528793625) (lf 103916399599773) (lf 1657386792527921200) (lf 12483584058))) (node (node (node (lf 86321394720907) (lf 14362124374) (lf 86321394720907) (lf 86321394720907)) (lf 15637749927) (lf 1695947) (lf 3473695)) (node (lf 99516339658901) (lf 97318524493969) (lf 118761685926038) (lf 3375457)) (node (lf 102814874558603) (lf 35737953558553) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 88521357598865) (lf 1532079) (lf 134706483585203) (lf 16643981347)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 1368227) (lf 811075) (lf 1693419988130267224)) (node (node (lf 87420906365067) (lf 131956831289446) (lf 87420906365067) (lf 87420906365067)) (lf 1417261) (lf 7583948873) (lf 3162419)) (node (lf 100615985504407) (lf 63225878470707) (lf 123709622509721) (lf 3375473)) (node (lf 103914386137229) (lf 9150449853405433594024) (lf 136905372803273) (lf 117658213859356))) (node (node (node (lf 84122371432583) (lf 133053390143546) (lf 84122371432583) (lf 84122371432583)) (lf 1368103) (lf 127007486189767) (lf 1999036)) (node (lf 97316511015053) (lf 15906349229) (lf 16309199059) (lf 3408193)) (node (lf 84628054252200188107210772) (lf 4094074931) (lf 1720522) (lf 3244411)) (node (lf 1288046537603203086) (lf 12550824091) (lf 15168258218) (lf 123155906297886))) (node (node (node (lf 5033517067) (lf 16107044931) (lf 5033517067) (lf 5033517067)) (lf 8486322024707362447522) (lf 15638012103) (lf 3211535)) (node (lf 12013707411) (lf 26941189365777) (lf 1098997070630109332) (lf 3490127)) (node (lf 1269787) (lf 1499191) (lf 16309346531) (lf 123154966773776)) (node (lf 18143888220177) (lf 12953559221) (lf 16175169712) (lf 13825064995))) (node (node (node (lf 112711552868493) (lf 133055269191766) (lf 112711552868493) (lf 112711552868493)) (lf 15637881001) (lf 630859) (lf 3195173)) (node (lf 17044108140563) (lf 106114751766673) (lf 1777753) (lf 3539297)) (node (lf 10671579275) (lf 35737953542169) (lf 127558852821190) (lf 117657945423896)) (node (lf 88521223381137) (lf 1433759) (lf 134156727763122) (lf 105564793733166)))) (node (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 434221) (lf 1876169) (lf 136905641238745)) (node (node (lf 96216999387271) (lf 136355548954736) (lf 96216999387271) (lf 96216999387271)) (lf 7315234859) (lf 7584096333) (lf 3359031)) (node (lf 118209782161559) (lf 133602945179827) (lf 136904298930389) (lf 3539313)) (node (lf 846764701413228684) (lf 4094124075) (lf 9150666052579048063176) (lf 131951865233436))) (node (node (node (lf 110511187370119) (lf 117660629778496) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 127008023109831) (lf 3162371)) (node (lf 792713258540826760) (lf 1360113478899417126) (lf 133605092909203) (lf 3522881)) (node (lf 119307817394327) (lf 7852236853) (lf 14094516378) (lf 3383707)) (node (lf 720663361889681550) (lf 35738222026805) (lf 16175177933) (lf 131951999451166))) (node (node (node (lf 13624254603) (lf 123159127523406) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 1044953874296258696) (lf 3293463)) (node (lf 14161207443) (lf 35737416622097) (lf 1540279456911474710) (lf 3342675)) (node (lf 32437673615379) (lf 1396146674501828630) (lf 958565) (lf 133050571571216)) (node (lf 53328528777233) (lf 12685058205) (lf 7852679267) (lf 15033172003))) (node (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 32438747504683) (lf 13758980237) (lf 3326245)) (node (lf 30238650327059) (lf 132504104607913) (lf 66526963769431) (lf 3309923)) (node (lf 6862900449933387776138) (lf 66524816023577) (lf 1908841) (lf 126454038577176)) (node (lf 123705863938193) (lf 1441187618913452080) (lf 66528306159701) (lf 123156980039726))))) (node (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 123708011454609) (lf 12953559217) (lf 16443662517)) (node (node (lf 43432789794827) (lf 15436914790) (lf 43432789794827) (lf 43432789794827)) (lf 102815948431499) (lf 13893189830) (lf 3375405)) (node (lf 47832447049751) (lf 8855301943827497320592) (lf 66526426865689) (lf 3506535)) (node (lf 85835946946058649289785356) (lf 106115288703129) (lf 108807751456828358694338600) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 113262180548666) (lf 10134610055) (lf 10134610055)) (lf 1417385) (lf 1630279) (lf 136905573990584)) (node (lf 113811198697611) (lf 12684992683) (lf 63227757764691) (lf 3522871)) (node (lf 118208171532423) (lf 6863008549520194945170) (lf 136904298930329) (lf 3375481)) (node (lf 18144022454287) (lf 11584825526706189451290) (lf 15906660523) (lf 95668115193886))) (node (node (node (lf 110512261243017) (lf 131954281152576) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196615) (lf 1035941177416278150) (lf 3293443)) (node (lf 3422724115) (lf 11879702695) (lf 7852499029) (lf 3342661)) (node (lf 119309428007061) (lf 16443154611) (lf 1585320401323098144) (lf 95667175669776)) (node (lf 53328528793629) (lf 12953559227) (lf 16175177901) (lf 12214255651))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 11879653543) (lf 1679563) (lf 3391773)) (node (lf 10182981059645284720658) (lf 62126769446953) (lf 118211661586583) (lf 3539287)) (node (lf 10671595675) (lf 35737953558581) (lf 1892455) (lf 10939990040)) (node (lf 53330676293649) (lf 1581231) (lf 7718199347) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 352291) (lf 581699) (lf 9150688575524852891828)) (node (node (lf 43433863536647) (lf 16242221170) (lf 43433863536647) (lf 43433863536647)) (lf 11745452171) (lf 6510207053) (lf 3457327)) (node (lf 100615582834835) (lf 32439284441139) (lf 119311441764505) (lf 3342697)) (node (lf 103914386186389) (lf 136902151184553) (lf 132506789404841) (lf 105563585773596))) (node (node (node (lf 13355901063) (lf 15369453626) (lf 13355901063) (lf 13355901063)) (lf 1876141) (lf 56630151012359) (lf 16443613373)) (node (lf 6420178585566483398790) (lf 11879686285) (lf 14430150867) (lf 3277117)) (node (lf 7896026202252887867526) (lf 8929061901273685835922) (lf 9150562459341049888920) (lf 3539321)) (node (lf 1288047087694594070) (lf 103916399648923) (lf 15839543466) (lf 10603749406))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (lf 127005338427527) (lf 860233) (lf 3482023)) (node (lf 5570256915) (lf 792729753094504590) (lf 16443416787) (lf 3359055)) (node (lf 7969822186296669536392) (lf 16443220149) (lf 15101264032) (lf 9664225296)) (node (lf 35736342749201) (lf 12685107373) (lf 132507057856689) (lf 12885426211))) (node (node (node (lf 95117487743115) (lf 15369683030) (lf 95117487743115) (lf 95117487743115)) (lf 12416589993) (lf 13893197963) (lf 3490079)) (node (lf 117108525703317) (lf 132503030849705) (lf 972895731106496662) (lf 3440993)) (node (lf 10537361547) (lf 66524816023607) (lf 1612345298024710182) (lf 105563317338136)) (node (lf 123705863954585) (lf 1532063) (lf 133605898215603) (lf 16644333688)))) (node (node (node (node (lf 1006706695) (lf 12214640694) (lf 1006706695) (lf 1006706695)) (lf 1400995) (lf 11953940565911115726914) (lf 1693419988130267192)) (node (node (lf 96216999387275) (lf 133056342933606) (lf 96216999387275) (lf 96216999387275)) (lf 3288703019) (lf 7584096335) (lf 3277107)) (node (lf 118208171548823) (lf 63225610002451) (lf 136903762043081) (lf 3441009)) (node (lf 6936696433977169445004) (lf 1531963) (lf 136905372803241) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 136351925076026) (lf 92918464454791) (lf 92918464454791)) (lf 30239724216359) (lf 127008023060679) (lf 1933500)) (node (lf 97316510998665) (lf 15906218125) (lf 14295916691) (lf 3440961)) (node (lf 84628054252200188107210760) (lf 7852171315) (lf 1720474) (lf 3277179)) (node (lf 88521357615247) (lf 12550758555) (lf 1941613) (lf 10604027934))) (node (node (node (lf 9597722763) (lf 16241279043) (lf 9597722763) (lf 9597722763)) (lf 8486285992611741450374) (lf 13490512009) (lf 3391763)) (node (lf 14161191059) (lf 62125695688749) (lf 1761367) (lf 3539279)) (node (lf 17044376608787) (lf 31339772796951) (lf 1089997568963535010) (lf 15369109520)) (node (lf 35736342732825) (lf 106115557073053) (lf 16175136944) (lf 13825761358))) (node (node (node (lf 112711552966797) (lf 136353804124246) (lf 112711552966797) (lf 112711552966797)) (lf 15637749897) (lf 761933) (lf 3227941)) (node (lf 30238650343447) (lf 132504104607917) (lf 53332287348821) (lf 3162467)) (node (lf 12550660251) (lf 66524816023605) (lf 127558852821158) (lf 123155503644696)) (node (lf 106113677893785) (lf 864793395251757214) (lf 1099011914909499570) (lf 11677491246)))) (node (node (node (node (lf 4764917767) (lf 133053121708086) (lf 4764917767) (lf 4764917767)) (lf 10773348927599370633250) (lf 1745101) (lf 136905641238713)) (node (node (lf 113809185431687) (lf 136355683172466) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 7584096329) (lf 3408183)) (node (lf 100615985488019) (lf 102816485367955) (lf 123709622493337) (lf 3277173)) (node (lf 846763051944411276) (lf 4094124059) (lf 8855486620552901755048) (lf 133051376877596))) (node (node (node (lf 110512261111943) (lf 123158187999296) (lf 110512261111943) (lf 110512261111943)) (lf 56628003266567) (lf 118211393151111) (lf 3187075)) (node (lf 792721505079378056) (lf 1360113478899417102) (lf 16309182611) (lf 3547567)) (node (lf 101715094462601) (lf 7852171285) (lf 53332555767837) (lf 83572547584016)) (node (lf 1318945) (lf 35738222026797) (lf 16175177901) (lf 133051511095326))) (node (node (node (lf 10403045515) (lf 13825253454) (lf 10403045515) (lf 10403045515)) (lf 3825541159) (lf 1663051) (lf 3424537)) (node (lf 12013756563) (lf 62126769446959) (lf 1540279456911376406) (lf 3359063)) (node (lf 32437673615371) (lf 1396146674501730326) (lf 1876195) (lf 136349106503696)) (node (lf 53330676293661) (lf 12684992669) (lf 7852679251) (lf 15033720928))) (node (node (node (lf 25840603766799) (lf 131956428636256) (lf 25840603766799) (lf 25840603766799)) (lf 32438747488267) (lf 15906480269) (lf 3162407)) (node (lf 47830836371475) (lf 132503030800529) (lf 53332287348761) (lf 3342691)) (node (lf 1286173) (lf 136901614297269) (lf 66528037642343) (lf 131951596797976)) (node (lf 123708011454621) (lf 1441187618913452064) (lf 13724904574675183108148) (lf 11677769774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd2450c4b909d1 0x1d32451c2e105d2 0x228e451874705be 0x220c452c49710d1) (w 0x1cf438048a7913a 0x19a639e86688e03 0x22ae0d788a98d66 0x1c0c456c72b0d19)) (q (w 0x22c60308488915f 0x220a459c2a90901 0x1aca45ac87d0afe 0x18405748b78e7a) (w 0x22ee05184889173 0x19aa35ec6530d79 0x1aea45ec7030e56 0x22fe33784030ca2))) (q (q (w 0x1adc460c72b0e51 0x100c462c6171187 0x1ca43958716918f 0x2326013848a8e2f) (w 0x1092465c5550ae9 0x1cf434448cd8a32 0x1ca439586ee919f 0x23462bf86148ddf)) (q (w 0x1862469c73d0e4d 0x1bb2394c64d0e52 0x1c0439348d58e7a 0x15fc468856911af) (w 0x1aa639e86a891b3 0x1ef446dc4a10e85 0x1b14375867a91bb 0x1c1246fc417043e)))) (q (q (q (w 0x22dc34448e18c9e 0x234e469869c8d13 0x121a471c46d0a69 0x10f424348e5884e) (w 0x23a613685a291cf 0x14e4475c05f0911 0x194c33848ed88de 0x23be04f848a8ce3)) (q (w 0x16e433b87250e21 0x19de11e82bc8b73 0x100a388c5e90b59 0x1c6c33648f185be) (w 0xf043ce48f38d1e 0x23de08d84f091eb 0x23e60e981cf0ea9 0xd6a34ac7310d29))) (q (q (w 0x160c2e648fb86de 0x23cc0d8458385b6 0xe741cf82c311fb 0x73407b81b291ff) (w 0x240e1a083269203 0x241615382ab0c65 0x1742483c6a90d65 0x16ec2d849098b76)) (q (w 0x2436102854c9217 0x18a2487c7250d85 0x22a40d949118a36 0xf4441149138802) (w 0xf9c3d3491587b6 0x1f6c009491787d2 0x246e1c1814a9233 0x1aec378c6f30de1))))) (q (q (q (q (w 0x1b4e38d86d2923b 0x1a4436ac6f30da9 0x193632686a08e37 0x247e0b5816f0025) (w 0x247a355c73b0d55 0x4a48fc1710f9a 0x1f7c00947d18fa2 0x1f363e680128fbf)) (q (w 0x1a3a466c50f1199 0x1ae4160868f8c9e 0x248e39e869c9243 0x1aca492c8c30c31) (w 0x24a61af89279246 0xd7c495c6510d49 0x1594318492d8cde 0x1cac370492f8ac6))) (q (q (w 0x137c498c66b0dc3 0x24d639e86de9267 0x193433549378e4e 0x19bc49583609273) (w 0x1f263e480129277 0x1b42349c6530d25 0xdbc43b493d8dc2 0x19ba49fc83d1026)) (q (w 0x22dc36f46518ca2 0x20fc1b788828cdf 0x191434b46df902a 0x8ca322c6790636) (w 0x105a34bc86f0fb6 0x159431947db8d82 0x192c33e48b78ac6 0x11bc29c464b843e)))) (q (q (q (w 0x250606e85368cfb 0x10024a1c6010c4d 0x12ec2764945923a 0x20ec05287d0928f) (w 0x16e62dc821e814b 0x16ba4a4c6010be5 0x2484200494b8aaa 0x253e0b98012929b)) (q (w 0x6b2367c73d0d9d 0x180431141ad9272 0x2546369866c8e7b 0x1b8a4a9c5c50ba9) (w 0x22b4350495591c2 0x22b649981b28d43 0x1e6a4abc7a70ff6 0x20d24acc8310782))) (q (q (w 0x15b24adc79f0782 0x22fc0d9495d8afe 0x1f163e2801292bf 0x6ca3ebc7d70025) (w 0x95a4b0c2c111e6 0x9b42eb4257842a 0x56c3cd496384ce 0x18924b2c8310f76)) (q (w 0x175a4b3c5610aca 0x193c38c496988b2 0x25b603385b092d7 0x25be3fd84fd1011) (w 0x25c615382b50b61 0x175a4b9c4410915 0x10fc24549758afa 0x13ae25784ea92ef)))))) (q (q (q (q (q (w 0x25e6113822d0729 0x12324bdc4af0849 0x9d422e497d887e 0x2606250887292ff) (w 0x18f24c1c6a10585 0x1433989858e62 0x15f430b4987843e 0x17f62fe86189313)) (q (w 0x17524c5c5090c31 0x1a24200498d85a2 0x18f4002498f857e 0x5cc3ef463d8c7e) (w 0xd7c469861a8c7f 0xdb41b7878291a7 0x95610a82549323 0x264e3f8836f0fe9))) (q (q (w 0x1ab24cac1770a6d 0xdcc30c46538ca6 0x262e1b9898a8d5b 0x155a4cbc23d0add) (w 0x1a8a2abc21b0abe 0x19c2da49998c9e 0x11b4246499b80ca 0x267e2368488933b)) (q (w 0x268603080630b69 0x186a4d1c4a110c9 0x16ec2d749a58afe 0x193e32786b8934f) (w 0x1c624d4c5fb0c61 0x18d2327c4030c9e 0x26ae2fd87198776 0x1eb24d6c5bb0c61)))) (q (q (q (w 0x12ec29e49af86de 0x249c1ae49b182f2 0xd724dac3ff1367 0x6b61b980f7035a) (w 0x18c24dbc1790a6d 0x1c124dcc637069e 0xbec05c47059332 0x26ee2c685d09333)) (q (w 0x1d6a4dec46d0a79 0xb7c4dfc80505ba 0x228c4df49c18572 0x270e2668548937f) (w 0x10924e2c3731095 0x12e429e49c39386 0x1c0e3958702938f 0x2924e4c43d0919))) (q (q (w 0x1d32052c83b0152 0x114c27649cb8936 0x272e4e58846939b 0x17442ea82730b41) (w 0x142c28884248b43 0x27460f5854c939f 0x1092350c6a10579 0x114c21249d38a46)) (q (w 0x275e1a183e093ab 0xc1a4ecc5030c31 0x152a183c309044e 0x248c38a43098372) (w 0x15b4382835e93b7 0x189c13a859e93bb 0x1d9c00949df8c46 0x2786326835c8ecf))))) (q (q (q (q (w 0x105c00289850d81 0xc3c18989868d83 0x8861108012930b 0x18da4f1c5510be5) (w 0x134c31849e58776 0x8ac022842493cf 0x27a62298444808b 0x13b24a2c9450a8d)) (q (w 0x119c29c49eb8972 0x23de46688f693db 0x121a4f7c4b50a6d 0x145c31149f188da) (w 0x9d431349f38b36 0x273427949f58c46 0x27de4938402939b 0x226a322c645043d))) (q (q (w 0x13724fcc62b0972 0x14d24fdc1af1262 0x3e40d749fd8972 0x2806103854c93ff) (w 0x18c2501c5550be1 0x6ca502c635056a 0xffa503c35d1272 0xbf42e94925924a)) (q (w 0x105c48786d89413 0x147c21244a38946 0xb444ba46d98a4a 0x243e1be84030c36) (w 0x6ba4bac51d13a5 0x13fc49949d382b6 0x23aa505c9ff01f2 0x17042d648eb80ce)))) (q (q (q (w 0x24ae49586e4941b 0x6bc49cc93906b9 0x137449881b2941f 0x284e24b88049423) (w 0x41c499c933035d 0x285e1338256942b 0x105a50cc3d10f11 0xd40a546c78d8e)) (q (w 0x28762a487fc9437 0x1a7250fc37d0fe9 0x245c3fa469d91aa 0x245e04c848891ab) (w 0x153a372c6f30dc9 0x1afc35346f38406 0x13a401784ec8d4f 0x122401584869443))) (q (q (w 0x289630285f09447 0x1532513c5350b4a 0x13d42a44a29837e 0x288422384e89457) (w 0x121c5118448945b 0x28be28985488893 0x1094518c47b0a69 0x6ba513c801144e)) (q (w 0x126c3a34a33820e 0x270e40089c2946b 0x18a251bc57f0ad1 0x28e62c9857704d2) (w 0x28ee2c9824b0aed 0x1112361c6c3082d 0x28f62ba85770062 0x15ea51fc4410af5))))))) (q (q (q (q (q (q (w 0x1092474c57511d2 0x200425a8a418b82 0x8143b44a27944e 0x290e3f8899306e6) (w 0x14d2522c6010c61 0x3e43b44a4788ce 0x1b1420b4a4989be 0x20045238424882f)) (q (w 0x292e15285d48d8b 0x2912526c4010fe9 0x292c2d84a4f944e 0x2946083835c9497) (w 0x1fe424b85a11009 0x289c400853508da 0x1b142698a1d149e 0x1b1451386308d8b))) (q (q (w 0x294e30286308d8b 0x289252ac43d09d1 0x109252bc6c50aaa 0x200452b8a5988ce) (w 0x289c36285550b5a 0x295e2c585d08d8b 0x249252dc93709b5 0x2040d84a5d86fa)) (q (w 0x29860f9854c94bf 0x1b12531c36d0805 0x86419649c39386 0x94e10a8252865b) (w 0x183a12dc21504b5 0x864195460f8aca 0xa4e10b82928657 0xcba12cc21504b1)))) (q (q (q (w 0x864194432f8432 0xc9e10c83268653 0x167a2cec5610b39 0x15842d1459f8ac2) (w 0x240e10c89028b47 0xa024dfc3f9137d 0x156c2c24281841e 0x17fe2ae85fe8b0b)) (q (w 0xa0a230c41108c1 0x156c2c34283841e 0x16262ad85888b0f 0xc6218dc2110635) (w 0x83412043198422 0x12b620984ac8483 0x90a255c4130955 0x103c2184243841a))) (q (q (w 0x154e10985528863 0x124a7c7ef129d 0x192400246478c8e 0x190632080048c93) (w 0x342002c6430009 0x19cc10f40d18cae 0x195e33a821e8c87 0x87a339c679043d)) (q (w 0x1a1c151421f8cf6 0x19d639a862c8547 0x18b233cc7370c59 0x1cec333462d8e72) (w 0x34639d80d08ccf 0x198232fc72b0cbd 0x1cc437b46618d7e 0x196e398865a8cf7))))) (q (q (q (q (w 0x1a0a33fc7310cfd 0x1ccc32046838e62 0x195e39986568c83 0x12343c7250df1) (w 0x1c9436140058e4a 0x1b0e38986fa8d7f 0x1972339c7130ce5 0x1bac36d465d8dd6)) (q (w 0x191e37586468db7 0x199220bc6eb082d 0x1ac434d46658d62 0x192635886488d37) (w 0x4a10ac2150025 0x86c0094225844a 0x85e10b80128437 0x4a10cc2190025))) (q (q (w 0x1f4c00942238446 0x1bae3d280128d63 0x4a37bc7e30025 0x1f9c00946f98fd6) (w 0x1c4e3c380128df7 0x4a392c7ef0025 0x2c11940138e8a 0x3e00782328017)) (q (w 0x154a008c0110465 0x25b2119c559082a 0x734505455380ca 0x1cae52d88d08ab3) (w 0x1941db88b30525 0x289c23385b10a72 0x94419347319386 0x1cd61fd86168e67)))) (q (q (q (w 0x1cde007800b0431 0xdf439cc3c107fd 0x1d162e285a08e77 0x13723c3c6470d31) (w 0x11223d2c619126e 0x1a9c1ae47d388c6 0x17cc26785f88fc7 0x12144a881b08fcf)) (q (w 0x1fbe12882148fd7 0x1bfa459c1f11469 0x7f42a6496d8c92 0x282e461861a9387) (w 0xb442be8a278806 0x1f1251ac5d50ba2 0x296e00780110016 0x1e9a4f1c30d13c5))) (q (q (w 0x75c0e5878902ce 0x299625285368f13 0x29a626e8a6782aa 0x1e92535c0f913f5) (w 0x22a41ff47a581f6 0x29be267863494db 0x13c2538c3d10c69 0x3ec26e4a7381e6)) (q (w 0x1e961b987a494eb 0x2842386c4170e19 0x284628180f90392 0x29de1ff89ab0c31) (w 0x1b9c49a86bd0e4e 0x195c385858494f3 0x288406c87c494f7 0x177c3944a7d89da)))))) (q (q (q (q (q (w 0x177e4ff8a6b0cd6 0x14dc06c80670f89 0x29fe2768a210a6a 0x288c3e24a81895e) (w 0x18623e2c53311d6 0x290c2f1c35d0bc6 0x18ac3f948eb8fe2 0x1e242ef87a702ee)) (q (w 0x27fa3c4c15506fa 0x23ac26e4a438392 0x193437088c107ca 0x1e9c07c89ff0cd6) (w 0x1fd2475c1bf03e6 0x5542a688eb0f12 0x147c3fd85370ed2 0x152427a850b099a))) (q (q (w 0x201c4048801084a 0x14742a447898e62 0x1e263c48801084a 0x117c475c1550a71) (w 0x2a1630486309507 0x2a1e252845f0a69 0x183a544c34f0c6d 0x109c2794a8b869e)) (q (w 0x2a3e01584f2951b 0x2a2e3188a8b0c6d 0x251252dc80114b5 0x1714318494583be) (w 0x2a4e04686c09523 0x13b254ac2650b09 0xab431b4a97822e 0x9dc0a84a998baa)))) (q (q (q (w 0x2a7617c8a5a9537 0xffa54fc9e71515 0x16342ba4aa183ca 0x2a9622a85d09547) (w 0x1212553c3010bad 0x10b621684df0032 0x17fa554c5550b59 0x17c219dc61b0676)) (q (w 0x1852555c6050962 0x181c2f9433b8676 0x71c0ef88d4955b 0x2abe239853891ab) (w 0x12d43624ab182de 0x1862559c801084a 0x150a54ac615152a 0x16b22a1c6bf0dd2))) (q (q (w 0x2a0235fc5bd08ce 0x16ec4d68a8b09a6 0x2ad623e80ba8dd3 0x29fa55bc42709e1) (w 0x192c3874a7f8972 0xffc48e85469573 0x2aee1538292923b 0x28d24e3c16f138d)) (q (w 0x1fd44c987a703a6 0x16ec1f183eb07de 0x2aba4c9c62b0fe6 0x264c5094abd82f6) (w 0x25be403896f1012 0x11cc29c80650b69 0x15ec22a85769327 0x2b061d68636957f))))) (q (q (q (q (w 0x175430385991539 0x20142dd89ad1212 0x2a7624c8747092e 0x2512561c96f0d8a) (w 0x15f455349458782 0x27b454e8ab2958b 0x16ec38889ac953b 0x2a742998a131567)) (q (w 0x2b1e04386c0953b 0x25be5618a9d12dd 0x1ba64b786e91425 0x284a54ec44309e1) (w 0x29fc36284591212 0x1b164b786e90972 0x2422374caa509d1 0x17841ae496f88b2))) (q (q (w 0x16ec4b786e894ff 0x181c19085f28dd3 0x14e407084c09587 0x107c2338a471593) (w 0x2b360ff854c9597 0x292627a85251491 0x14e2567c5110a91 0x15343fe4ad188be)) (q (w 0x17045454ad38d8a 0x2a2a56bc41f15ab 0x2b5c3c44ad98b8a 0x28723c4c6c50ffa) (w 0x29a42ef4a1d8d8a 0x22cc3d345df81f2 0x1fd41be8a790bbe 0x1e242928769037e)))) (q (q (q (w 0x287427a86c50ffa 0xf8c403880915a6 0x16ec402862b0fe6 0x1e2420d88071516) (w 0x1ff43c48acf0ff6 0x16342ab45df8d8a 0x54c06980f08f13 0x26ac1ff47f582a2)) (q (w 0x2b5e4b785489357 0x1b143fe85df0e62 0x186c1038a1e95b7 0x24d404087270e8e) (w 0x15fc2158a4912ae 0x22cc3d380f9037e 0x2b4c56d880509ea 0x1da428887fb1012))) (q (q (w 0x177c3988a1d0a4a 0x200a3a3c6c50ffa 0x114c22c87471196 0x1ff42ef8731143a) (w 0x16ec52b45df8d8a 0x1d1e2ef8a130d8b 0x175450482d11499 0xa9c2128a5b0b2a)) (q (w 0x182430583bb08ce 0x26b431b85ad0b5e 0xa4a3b4c8010b76 0x11cc15388d51432) (w 0x16ec31b85ad0b5e 0x20142ca89089167 0xc412948d5892e 0x26b24abc5770aea)))))))) (q (q (q (q (q (q (q (w 0x23544028425099e 0x27b429b8801092e 0x18ac3f985df02ee 0x20163fe88070f4e) (w 0x138250cc5bd0ba1 0x16b2254c4a901fe 0x123c5634a1d8b7a 0x136c24284a70926)) (q (w 0x10b6215842d0952 0x129e28b850d0849 0x2a72286c0650525 0x114c51e45178256) (w 0x14842124a1f8aea 0x21c54945218a52 0x12a4216848509ee 0x10b624784930856))) (q (q (w 0x296a254c3b70a19 0x182c31482ad04de 0x26b42c586370ba6 0x2b2429a450d8b76) (w 0x170c4b886369493 0x14362868a12949b 0x16d23b4c8b30ed1 0x18a2254ca4d0952)) (q (w 0x5ac29b48b38722 0x1b9436a842c9527 0x2b1e1ed8636885b 0x18da506c4671419) (w 0x18d2564c5c3079e 0x177a569c60b0796 0x117c216450d8a1a 0x16ec3b485ad0d76)))) (q (q (q (w 0x177c3e187f70ffe 0x201c3fd842d9426 0x1ff428685571006 0x18dc1d885b28ed3) (w 0x16ce23389ed0b82 0x14dc1dc84bb0655 0x1f0c2998a7c8f87 0x18ac3f98abd0b52)) (q (w 0x12a429c47c3900e 0x1f0e31787c28953 0x1f0c31b83ab0b5d 0x201c31587f30952) (w 0x10942cd8629070a 0x1da454089f50b66 0x20045648ad314b6 0x1fcc28685570bbe))) (q (q (w 0x20143fe88070c56 0x200c2ab842c8953 0x10b640387fb0e8e 0x14364f685c11581) (w 0x200421685b3894e 0x18ac3f984a90bbe 0x10b640387fd100a 0x144c56544a98a92)) (q (w 0x200421684a912ea 0x9bc2eb442d8bbe 0x1d1e1ef86368953 0xe1431447698b86) (w 0x5423f9c5930f87 0x15f448447ff8082 0x200e25f85f89003 0x129a402c0f7035d))))) (q (q (q (q (w 0x17d2509c4b91462 0x293a53ec6030642 0x10b42ef87fd11aa 0x23565098a448ffb) (w 0x18ca509c0710171 0x17145224a4f8b8e 0x2b0625a8a81884a 0x8cc56dc67b0c85)) (q (w 0x1cc4291854895bb 0x10b62ef842d0ffa 0x167a2efc465090d 0x114c224473184e6) (w 0x133447147fd890e 0x1ff623687fc95bf 0x2922570c46311cd 0x11942124ae388c6))) (q (q (w 0x2b9e155829295cb 0x232621f88c909e1 0x277e20d860913bd 0x29d2574c4cf11c5) (w 0x107c5714a7589fe 0x2a16542842495c7 0x16d256acad50849 0x2bae23888b19162)) (q (w 0x16ec4b789e70a55 0x28762328a1c95db 0x238c29c80e10f89 0x3ac07247c588da) (w 0x1bbe377854695df 0x2bc617182e70c95 0x16062c082390ad5 0x14da579c1070365)))) (q (q (q (w 0x11b44724af581be 0x2bde238848891cb 0x2be625f81790a79 0x16ec4b789e70849) (w 0x106420f852a95f7 0x2bfe1a1832695fb 0x1752504c58f1411 0x2c0e1808b018b76)) (q (w 0x18d42fb83af0a6d 0x1c821d7c605096a 0x12fc54945f7882e 0x13c406e8a548e43) (w 0x11c41494a55887a 0x15d422c88e8960b 0x2b6620f8ad891d3 0x2c1e2c983930c51))) (q (q (w 0x26b24b1c9630aed 0x172c2014b098bd2 0x2c2e46086b30c36 0x65a586c33d0c2d) (w 0x1f143fc4b0f87a6 0x3dc503442d885a 0x2c4630386348f8b 0x18c2589c6070c65)) (q (w 0x2c562e285d10c3a 0x168a58bc5550be5 0x1e258cc45904e6 0x37410a4b1b88fa) (w 0x12843a44b1d805a 0x2c8614785b0963f 0x1f22591c4971021 0x126c3a44b2582c6)))))) (q (q (q (q (q (w 0x14f2594c811164f 0x2052595c46d097e 0x2072596c81d092e 0xdf44104b2f892e) (w 0x2cce24d88109663 0x207259ac5550b69 0x5945924b379646 0x2ce658f881c964b)) (q (w 0x2476284837d1239 0x192259dc689057d 0x190a59ec15d02be 0x87a59fc2d305b2) (w 0x22ea5a0c2d305b2 0x3c3e44b4388ca 0x192a5a2c8190022 0x2c5a24b4786f6))) (q (q (w 0x134c26685f0968b 0x2d2e4f888109693 0x16d25a6c3d10c6d 0x15545a44b4f8aae) (w 0x2d4e2a6881496a3 0x12225aac2c50ba9 0xfd43d44b578596 0x14e4070853496b3)) (q (w 0x2d761ee863496b7 0xcea456c0f91159 0x20645a2433b8bee 0xf440b4819a8bef) (w 0xb7c2bf8a26968b 0x186c46b856c944f 0xab4158863691af 0x2d86136825896bf)))) (q (q (q (w 0x287c5b1c4590849 0x1e25b2c55516a2 0xace0cc819b0566 0x2d9e1c3838d0bed) (w 0x1e12178c2f10ba9 0x10fc4774b6983ba 0x13a458e84f091df 0x15f411a88d296d7)) (q (w 0x100a5b6c5750af6 0x36c10c49299252 0x17c41a3832681b7 0x114c2234b6f8bf2) (w 0x2dc627984ed088f 0x126c3aa4b738976 0x2dde25c85f896eb 0x12e42f883470bf1))) (q (q (w 0x2dee14c898696f3 0x12e45bc83270bf1 0x24a61b6892896f3 0x15d42bd826d04a5) (w 0xf040ed840096fb 0x18fe0ba863e96ff 0x16b2054c0a912e5 0x15ea573c5b515ce)) (q (w 0x10dc2124b81887a 0x2e1623685b49707 0x224a5c3c2e10e95 0x1a0c3214b8992ce) (w 0x2e3618a835a9717 0xaf2531c2df14c5 0x115427846898d12 0x248c1ad4b8f88b2))))) (q (q (q (q (w 0xac2234b918d66 0x15ea223c4f309da 0x16725c9c0290056 0x59c29c4b95971e) (w 0x1c006812e972f 0x2e661f98814825f 0x261e13e827f130d 0x10925cdc23d10f9)) (q (w 0x29bc29b4b9d93de 0x2e7e36c854e94df 0xecc2d785c30e6d 0x188c48183410ac2) (w 0x18d21d9c62713ea 0x2e8630085f30752 0x240c1188b630c49 0x38c1d98ba1064e))) (q (q (w 0xece30085f30be2 0x18ca5b1c5c10c61 0x158439b85c3079e 0x27d431189030682) (w 0x2d241d94ba18c4e 0x17c40718b631742 0x16d21d9c6010be6 0x1d2a5d0c5af08f6)) (q (w 0x125c41d4ba38936 0x1d0a5d3c83f174b 0x1d425d4c0830122 0x2eae5d487b100fe) (w 0x20525d6c497107d 0x41c26e4b9b9736 0x2e9e5d38846975f 0x20fc3d681d10e99)))) (q (q (q (w 0x2ece24b87b49763 0x125c4354bb58f62 0x2cb65968810976f 0x1e4a5dcc4971129) (w 0x2eee41387b102b6 0x20cc3de815b0f39 0x2efe07b895e977b 0x281a5dacbb50f79)) (q (w 0x125c3d84bc1820e 0x10ac2424bc38f7a 0x216a5e2c865112a 0x20ea5e3c873092e) (w 0x173424b8bc985be 0x20ec04887ac9797 0x3c00586f8979b 0x2c3e64bcf911e))) (q (q (w 0x1ef25e8c82f001e 0x445e84bd39766 0x2f5624b882697a3 0x1baa5ebc49b0f61) (w 0x443dc800b001e 0x126c3a14bd98f72 0x3c00887d097b7 0x20fa5eec8430016)) (q (w 0x1bbc30c4bdf8932 0x2f8655f84448ddf 0x20f25f1c5550af5 0x15da5f2c8450856) (w 0x12644134be78aaa 0x268a5f4c74b1056 0x1d406049a38932 0x2fb62dd85d297d7))))))) (q (q (q (q (q (q (w 0x211a5f7c4bd16e1 0x125c3ad4bf1974a 0x187e30f85d897e7 0x1dca5fac5d71039) (w 0x18043194bf7892e 0x2fee215881097f3 0x1ed25fec041017d 0x2dd443f48db91b6)) (q (w 0x2fcc3a84b7590ba 0x2dd65ba89a39346 0x2fce2768a210259 0x2f625ffcb9107f9) (w 0x153a600c2ef05d6 0x27c3754c03837e 0x15fc2e64c058132 0x258a604c2df180f))) (q (q (w 0xbfc5ec49638b32 0x10c0a64c0b85f2 0x303e103854e981b 0x2a262dd8a891359) (w 0x18ca608c06702f9 0x2422609c60b0796 0x2c544ba4c158b2e 0x2b4c60a8bd8962b)) (q (w 0x305e31587be982b 0x27d460a87ab0c02 0x182c1a48634982b 0x306e2dd86329833) (w 0x182c60ccc190c4d 0x305660a8bd9183b 0x242460a861d1359 0x307e0b88536982b)))) (q (q (q (w 0x308622c84531195 0x308e23285c11551 0x308c21284b511c5 0x2bd2611c7b9086a) (w 0x12d45124c2581c6 0x119c613c425144b 0x1ee461286eb0876 0x1baa612c0690aaa)) (q (w 0x1f9c52c843b097e 0x1ee40348c250bf2 0x11cc3754c258aaa 0x1c6c1604c29897e) (w 0xf8c5d488a3090a 0x268402e8327017a 0x1baa38dc45f001a 0x9243d3871b15ea))) (q (q (w 0x1ef45ec82670496 0x17e41a385bb0b86 0x2afc11a8c290be2 0x1ec4213843b08ae) (w 0x155461285af1846 0x1ee46128ba1184e 0x1554555471b8aaa 0x1c6c55487b91482)) (q (w 0x9cc05e8bda9483 0x1afc23f87bd0b46 0x2e4c0128a25084a 0x1ec43dc8a3d088a) (w 0x155438d8aa91846 0x175c3de44459482 0x289605e87430936 0x255c51ec31d1559))))) (q (q (q (q (w 0x16c512826717b2 0xaac3d889a1051e 0x115438d85b51552 0x111455f8c2308ae) (w 0x37c29d4a258aaa 0x1e9229dc4bf0bf2 0x14ec37547a58a06 0x1c6c222843b144a)) (q (w 0x24144a544458aaa 0xc7451d8bd90b86 0x155430083b30be6 0x1c6e23985b48a77) (w 0x1092222c53b0889 0x2f62482c5bd0b1a 0xa3c1458b7d147a 0x15542bd826d000e))) (q (q (w 0xa4a145c4451196 0x38c19086eb049e 0xc8630385f10be6 0x15ec13682ab17b2) (w 0xa2c22288cb0aaa 0x15ec11683208557 0xc8614584450aaa 0x2df2399c7330dd5)) (q (w 0x15ec39980090646 0xa2c14288030e67 0x9b41908bd90512 0x111446585550af6) (w 0x1eb448687b4944b 0xdcc1b784a10ec6 0xaf434688c10c2e 0x2f43d4874305c2)))) (q (q (q (w 0x116c3758b9304a2 0x17543de85a3144a 0x17cc2fd86010f82 0xa1414487a70e66) (w 0xc845ec82a50552 0x15f413d828b0556 0x15542bd826d046a 0x17fa142c4451196)) (q (w 0xb5c32585070e46 0x17342c1861b0c2e 0x1a8c491896b0e4e 0x53c3b1837306b6) (w 0x1e8c15c8b7d005a 0x1ea42bd82350f6e 0x1e9c1278c288517 0xc741a083450516))) (q (q (w 0x181c2f885f3061a 0x23a45ec845b0662 0x170c3e087bd0b46 0x176c3dc853b0b76) (w 0x232c2bd826d0afa 0x16bc2db85b5088a 0x1db2142c555050a 0x1daa145c8370a06)) (q (w 0x1dda154c8210a06 0x220a155c4fd0a06 0xc86155878309fe 0xd0643585090ee9) (w 0xd1c2f680e30659 0xc841a08876865b 0x13a422a8a2c8643 0x111624c87b0868b)))))) (q (q (q (q (q (w 0x164283c47f00f1 0x14ee0cd81a10c6e 0x160e17e82f717b1 0x175a142c2850f7d) (w 0x70440245ed8b2e 0x1cce24b8bf48be3 0x23e43a181e70f69 0xbf417b85f68f4f)) (q (w 0x1ee62e086368f6f 0x207a402c05d00f5 0xbd459c48e98c56 0x2c7a47cc7b70bee) (w 0x1edc40e88f905f6 0xbd417d85f68f6f 0x10243db8b5291f3 0x289607681528f6f))) (q (q (w 0x27c251dc0911021 0x181c4744a41886a 0xf8c40584070c6a 0x183421247b78f6e) (w 0x14841c58a248c1b 0x43408987c895eb 0x1cc1f08636963f 0x7c42a64b3988fe)) (q (w 0x106420f852c9743 0x17602e8b1a9753 0x2d9a3dbc3e50f6d 0x1e9c5d843818702) (w 0xaae15583408f4f 0x2c7a1a0c0a11809 0x4439b4b1b822a 0x24162b189048e6f)))) (q (q (q (w 0x2bd2211c42313bd 0x10643e949df8462 0x1d603a8b388fa7 0x2f4248ec1e51239) (w 0x9c5474af5905e 0x1c004817c951f 0x2ce617985d6963f 0x2d8245dc46d1175)) (q (w 0x15b2018c0310ae6 0x1bfc11945738856 0x2d9e0ec878e96c3 0x2ec62bb8abf0b45) (w 0x2f463da82070e85 0x16bc2d680690525 0x3016205863297eb 0x18922c3cab90b0d))) (q (q (w 0x44392434f869e 0x224e449800b001e 0x288a55ccbe10af5 0x171c2ea4be188da) (w 0x309606c812c9847 0x1ed223fc47f00f5 0x18da222c743088a 0x126c4344c298b8e)) (q (w 0x1d7424d88669857 0x3c008821a985b 0x8522afc55f0016 0x19cc3574c2f8022) (w 0x30c64ba85488d5f 0x185a619c2a91025 0x12e45104c358afe 0x5640ab8648986f))))) (q (q (q (q (w 0x30ee0b885389873 0x1baa61ec4910d8d 0x15fc2b54c3f81b2 0x310e21587b09883) (w 0x234a224c46d0891 0x31161b9850301f6 0x1d9a623c1eb0a9d 0x85a08fc11f024a)) (q (w 0x1f5a092c0110016 0x2184008800f0016 0x218c11e88109893 0x17b617e85ec9897) (w 0x18d430489530849 0x18445c485d70b2a 0x18cc2e78624989b 0x22be45782c08b9f))) (q (q (w 0x269a2e7c5cf1899 0x3c0058c4f842e 0x182c628c55f0022 0xbdc2f685cf0aca) (w 0xf9c52d45cf989a 0xf1c3158af48bdb 0x157c39b8949179e 0xf643088b890022)) (q (w 0x174252dc5cf07aa 0x17625c4c5610ac6 0x173c2cb86250c5e 0x18922e7ca5b05fa) (w 0x1c342c445d98c02 0xe3c2af8c4e8b13 0x269a312c5cf0712 0xe3c2af83970526)))) (q (q (q (w 0x1c3615c85cf0712 0x1c3441783c70c65 0xe24312800b0aca 0x18962dd85cf071e) (w 0x15942b08c0517d9 0xe3c2dd8625001e 0x174a312c5cf0712 0x189400885610816)) (q (w 0x173c1c4838f0b76 0x189400885650c66 0x173c1c783890b76 0x173c1c783890bda) (w 0x17b604188668817 0x189608380f70ee9 0xbdc2e7861f0c65 0x102e2dd840b07b2))) (q (q (w 0x1f7a2e7c23d13b9 0x187e00780110016 0x1db43d580f91051 0x1dac07c88128e1b) (w 0x7343aa49dd8c4a 0x3c0094a5b8392 0x187e43d861e980b 0x3c008800b0ded)) (q (w 0x445e7487b910e 0x2f3e11e8960910f 0x3136410823d1131 0x1212629c4b90a6d) (w 0x315e2158c558122 0x2dea62cc10706bd 0x316e16082bd009e 0x302262ec15b0be1))))))))) (q (q (q (q (q (q (q (q (w 0xff2327c2df0c9e 0x17742b54c5f8d12 0x17ec4f145dd8c2e 0x1c0c30b88fb0ad6) (w 0x15aa4f1c8c10c9a 0xb7c20047058e0a 0xdb40e583fe98c3 0x3196189836098c7)) (q (w 0x24442e4c678192 0x31ae048896098d3 0x31b616e807f12bd 0x188a34dc69b0e45) (w 0x211a2b0c5650ac2 0x3122391c9c11146 0x298a451c38b0726 0x1eca637c36d1366))) (q (q (w 0x11b442d4c7180fe 0x31d635e8aa098e7 0xff263bc37d1541 0xefc56e4c799186) (w 0x8d455f4add8c56 0x28fe1278a3e98f7 0x2d1a63ec49718e5 0x100447883bf077a)) (q (w 0xda43254b4785be 0x1f44cf4c7f86e2 0x320e55f84249903 0x109c24b89f110b5) (w 0x22ec3a94c85946e 0x321e24b84a110b6 0x267c04f80990435 0x125c250885b0ea6)))) (q (q (q (w 0x322e5ad821a9913 0x323612180010505 0x25ca48bc46f122d 0x11b45ad4c8f813e) (w 0x2e4e5c98ab89923 0x18f2649c1f5017d 0x149c3134c9582be 0x32660fc854c992f)) (q (w 0x11962de84650b61 0x16f464dc4670b61 0x1d4c4e187948b7b 0x74c0e781c510d6) (w 0x2b6056899e993b 0x327e0ad8acd0f29 0x21aa650c99f10b5 0x126442d4ca38942))) (q (q (w 0x329e2c685d6994b 0x27741b689b318c5 0x18f24d9c8130eea 0x9ec1674ca98206) (w 0x1a5a655c07d046a 0x2fb2656c3dd07be 0xbbc4c04caf8b1e 0x2c4434b4cb1995a)) (q (w 0x32d617582ef1967 0x26224c0ccb11302 0x21dc49f89898bf6 0x32c652286310ba6) (w 0x21aa65bc5bb0c6d 0x32e63a984a10a9a 0x32b417782ed10e6 0x1a5c1768cb89977))))) (q (q (q (q (w 0x18d431b86070562 0x32d665d8cb510e6 0x2c5e2bf8b1710e1 0x1522643cc8710d5) (w 0x18c42e28cb98db2 0x1f8a65dc60710de 0x21dc4c5872f0736 0x1dd440985fb0c02)) (q (w 0xe8c0d747e390d6 0xe6c4f04cbd8cd2 0xe7c4f0c1af0cd6 0x21ac4c08752997f) (w 0x260665a81f903ea 0x52a65ac7b90849 0x62c0c7804704d2 0x14e425a8425059e))) (q (q (w 0x3cc03e85c10b4e 0x169447581af0362 0x21bc1ff86b30cd2 0x17cc3188cad0776) (w 0x9245f34cc18bea 0x21cc2be857f10e2 0x1adc4608cb10c2e 0x1804317887707fe)) (q (w 0x1ecc41e8cc10bf6 0x1482660ccad0776 0x189c661ca450b82 0x33041b2893f0c02) (w 0x32dc4394cc190de 0x321c4394cc5990e 0x330431b8c990b76 0x32b46594cc19302)))) (q (q (q (w 0x17cc2d28630995b 0x331e51586189967 0x26cc6318cbd0d65 0x1dd41b689dd197e) (w 0x330441487b31026 0x322443949b3907a 0x2ab42fa8a89097e 0x21ac66283e10c0e)) (q (w 0x32fe101854c997b 0xf841148cbb0616 0x28ac492430b96be 0x17ec3008877127e) (w 0x32f418586351977 0x26cc3ca83c116be 0x32f2185c83d1052 0x32f66628631056a))) (q (q (w 0x21cc1ff88c31961 0x1804643862f127e 0x20f41e08cc5197a 0x962461c8290f2a) (w 0x169c29c82cf163e 0x56c0d8807d0aaa 0x19a441487b30f2a 0x24fc1ff86b31966)) (q (w 0x20f441487950782 0xad41f082290be6 0x325c31a89b30c62 0x18c415a83e10692) (w 0x26cc18588c30c6a 0xf0418588c31976 0x20a44d98795107a 0x56c33485f084b3)))))) (q (q (q (q (q (w 0xc2c3598c628617 0x1ecc3ca87750782 0x20a44d98259107a 0x18ac43a42599026) (w 0x964461c8290617 0x26064c0830a990f 0x6240c384c901cd 0x1a14140821d0536)) (q (w 0x13c31e86470cb2 0x274c0d880fd0206 0x26043ca815b074e 0x1ad433486a90cce) (w 0x1f6442784010d66 0x1ecc41e82b91026 0x18d2073c2d10266 0x39a099c343068e))) (q (q (w 0x1c8419340e7861a 0x230c3b48cad0452 0x32ac1d34187990e 0x248c35481b111f6) (w 0x24fc1ff86b30cd2 0x56c41e881310ee 0x18d415a89d68313 0xc2c0c48601148a)) (q (w 0xc343d981870f2a 0x39e4148c8701ce 0x67c31d81f50a0d 0x35411683470336) (w 0xcbc194800d01be 0x62615b8506830f 0x3540cd819f03ea 0xcb45b7800d01be)))) (q (q (q (w 0x61c31a86370bd6 0x39c1dd83c10f2a 0x39e41e8829190e 0xc3418a825910e9) (w 0x26d20c3c8131052 0x1dd41b687b313ba 0x7f40c4421d9026 0x3540cd819f0fc6)) (q (w 0xcb45b7800d01be 0x26cc31a86370bd6 0x1dd41b687b313ba 0xf043ca83bb1026) (w 0x61c073883d043a 0x93c16740d59052 0x20a406a830a81cf 0x35641e87b3193a))) (q (q (w 0xf820c3c4d30c69 0x180431a41899512 0x3561fa80d4843b 0x2fe2127c3d90d2d) (w 0x96631588750b86 0xfdc06ac3e701a9 0xa6e4588ae68503 0x8cc2b7431588da)) (q (w 0x19ec32d810b003e 0x2e341878313167e 0xca611e835b06be 0xa6e06a85550535) (w 0xd0e1b8823706b5 0x190c11982630ad5 0x22c324863d0dfe 0x8f415e82c3010a))))) (q (q (q (q (w 0xb0c1ac81b48a0f 0x17ae0ae8c9486b3 0x15aa32cc0fd1951 0x8dc4c246678466) (w 0x8ee13e827f0476 0x26143248b610b01 0xb4c15e45818626 0xc3c18983a10a0e)) (q (w 0x233c491870111f6 0x74c1ff862b0d66 0x16ec4d44507847a 0xb7c19488731316) (w 0x248c38088c1057a 0x8f435986b7119e 0x1f64435884f0a0e 0x2c04439432990da))) (q (q (w 0x19ee16882df0a0f 0xe8447d468587fa 0x1a1435983291246 0x8f441e8877127e) (w 0x2fb443943299026 0x2b042ca8bec8d53 0x21bc16882df10e6 0x15f41b285d88b2b)) (q (w 0x1c0c359856b0d0a 0x165415e868d119e 0x8f418683a10bea 0xecc2a886011026) (w 0x20f4194862b10ea 0x165641480d50ff6 0x21cc35ac5bb1489 0x330c3ba47e385be)))) (q (q (q (w 0x2ffc1b2836d1286 0x18ac43a85950fc6 0x20a4437823d0652 0x20f406a87fb1026) (w 0x6432d810a8653 0xb0c1af898b167e 0x233c49188c1057a 0x68c34286b30d6e)) (q (w 0xe842f982810bf6 0x21b4186830f0626 0x3543fd88130fb2 0x21d4438855510d6) (w 0xca443b893f0c56 0x204c47d8829107a 0x21dc34286b31246 0x3543fd883d127e))) (q (q (w 0x8d455f8c268b2b 0x155450685950cb7 0x20a4437862b10ea 0x10922cac32910e2) (w 0x15541d946858b8a 0x165431588750fc7 0xca6414832910e2 0x15542f989890aed)) (q (w 0x30244ed88fa8b2b 0x1a8447d48b1847a 0x155455f82350d43 0x109416f88b110e2) (w 0x16dc2dd85c110e6 0x21d431a86370c0a 0x21dc315839b073a 0x3543fd881310de))))))) (q (q (q (q (q (q (w 0x20f441483290776 0x18d430088749163 0xeec45889818c56 0x1eca194c8290652) (w 0x26a60d588b187d2 0xb442be857f0d51 0x6400f82c10ada 0x93e1ea824e8d53)) (q (w 0x21ca4d9c6591161 0xb5c28349d78b9a 0x21445849db85a2 0x261416d85069583) (w 0x6416889db1582 0x21b442782c3057a 0x2fb2283c23d0fb2 0x15f42bf887305fa))) (q (q (w 0x8cc00f896c96c3 0x2c4a4b6c56b0ada 0x21cc12786970b76 0x17fa5b0c57f16c2) (w 0x8cc28286c30e3e 0x1c7e2b586170c36 0x2d8443982f717d9 0x1c7a5b0c57d0afe)) (q (w 0xd7a5c6c8c10e06 0x1c7a283c23d0a0e 0x1a8c49188e10e4e 0x21dc5c6868d0a0e) (w 0x22c2283c30f047a 0x2b044ed89850116 0x21b442782c3057a 0x2e3643b83710fb2)))) (q (q (q (w 0x10be217831510b5 0x191c56081b51161 0x154411986fd085e 0x1c0c328856b0ada) (w 0x213c5c6868d0d22 0xe8c189823d0fb2 0x2d841d0850706ae 0x21ac194862b10ea)) (q (w 0x21dc41480d50ff6 0x2cf445845079026 0x213c1d382c30036 0xc9c2f9401b8fb2) (w 0x1f64427896d0186 0x8f42b5855110ea 0x2e3606a87fb1026 0x2e3421780d10c8d))) (q (q (w 0x12ac00d827f074a 0xcfc37e86ff0db6 0x8cc2fd85050662 0x185c30d871f0aa2) (w 0x1aac393856b0ada 0x1a7c491868f11c2 0x1f64427835b0d46 0x1fec409823d10d6)) (q (w 0x18ac43a8b6101aa 0x141c19488771052 0xd844d483a68037 0x15ac38486a70ca6) (w 0x276c63f86ff0466 0x1f6443682c3057a 0x197408540d1847a 0x8cc4b686fd02be))))) (q (q (q (q (w 0x15ac2b68c67003e 0x193438183a706c2 0x344345868d0d56 0xdcc11e87d9109e) (w 0x1a9c4d98360803f 0x1bfc119856b0e12 0x9fc13e8c7f0c86 0x6c1b48371003e)) (q (w 0x213c11e8b610a0e 0x1fec40987d910da 0x21d443b832901aa 0x21ca00dc8290c56) (w 0x97416d89570b1a 0x644c2401f8ff6 0x21b4427835f1582 0x80405f40d18fb2))) (q (q (w 0x232c17084570ea6 0x262c2be85850eea 0x34449187270c2e 0x276c00f864b0e1e) (w 0xb0c15e807d05a2 0x15543fd87d910da 0x1134409830f10e2 0x53c0fb80f0803f)) (q (w 0x255c22b838d02a2 0x15f43ba80f31196 0x193430b898b06be 0x204c00f868d1182) (w 0x1094610830d155a 0x21c44378555141a 0x2df421a885a803f 0x3463fd8015011e)))) (q (q (q (w 0x12c0448c7315cd 0xaf44ed80d1130a 0x1f64436884f0586 0x3543fd88131052) (w 0x283418687e7084a 0xa6a068c86f0aaa 0x6d4048885b08da 0xd5c06886910ca2)) (q (w 0x17ec25f801f06e2 0xe842f985f90fce 0x1fec409830d0746 0x1ecc2aa886b01aa) (w 0x18ac43a887107d2 0x328200fc3291052 0x1fec068c07d0122 0x269c2368bc68217))) (q (q (w 0x21ac161827b166a 0xa6e31588750aaa 0x6742db806b0545 0xf6c0fb89db0c6e) (w 0x56c2f587950c86 0x21b442783a702aa 0x277407e89870fb2 0xd6c1b083690206)) (q (w 0x233c355864d0686 0x7c14d868b0d1a 0x204c3ec886d109e 0x1ecc08588770ff6) (w 0x6c438832907d2 0x283432d80d51052 0x21d400d88710aaa 0x6e414886f0c56)))))) (q (q (q (q (q (w 0x7e04580850c8d 0xe3c12782590d2d 0x2b7c42d406b8712 0x29142e08497084a) (w 0x1ac4a185d908b2 0x102c439862b10ea 0x21ac414886f0036 0x9f415e401b8652)) (q (w 0x2d843334259853e 0x181431a42a38bb6 0x3f4458430f884a 0x1c5465b89d68663) (w 0xa7c1508259119e 0x2c3438f42598776 0x1a8c49188e10e4e 0x64323433f86b6))) (q (q (w 0xb0c1b08ac10662 0xa8c38486930d4e 0xdc463f821f0dfe 0x2d8412c833f06d2) (w 0x1f64436884f047a 0x32b212cc8751026 0xd943b4840d05f6 0x19343a9879506b6)) (q (w 0x1a340df81d1038e 0xeec435829b11fe 0xa6e31588750736 0xa6c11a8abf061d) (w 0xfa450687b30216 0x21bc12c88710aaa 0x21ac06a87fb1026 0xe741cd83bb0652)))) (q (q (q (w 0x20a431588750036 0x96410e887684b3 0x6c1dd862b10ea 0x1aa41af401b9052) (w 0x233c49187010b02 0x317c359827f04fa 0x21b4427867b07fa 0x165212cc23d0fb2)) (q (w 0x320a13fc67b18f2 0x1eca14dc5550c0a 0x2c4c34b42a393ba 0x2c0417b82fd049e) (w 0x8d413f424f8b76 0xe8412c8c5f10e2 0x19ec3158875061a 0x2d941848b9c84b3))) (q (q (w 0x155418a8abf141a 0x21bc11a823d10e2 0x21d406a87fb1026 0x9fe00d88290c56) (w 0x96633d825917fd 0x9641cd839d0d41 0x21dc49f828104fe 0x20a441e867b1026)) (q (w 0xfda12cc0d50ff6 0x25d429c854b0372 0xecc52285c10b4a 0x21d406a886f04b2) (w 0x6e600d88290c56 0x317412cc8f3057d 0x1dd43ca807f05c2 0x81c10281ff0ea6))))) (q (q (q (q (w 0x186c2fd8b1684ff 0xd62140c8750c32 0x1cbc34986710216 0x9fc2a584f50502) (w 0x1fec409830d0742 0x21d4127887301aa 0x6e464f88770c56 0x6b2127c8290036)) (q (w 0x8143a9877500fe 0x93c2a681bf040e 0x21dc06a87fb1026 0x20a400d81b9193e) (w 0x35453087b281ab 0x1dd4409887706e6 0x35600d81b9121a 0x29144a185c112e9))) (q (q (w 0x21d40dc80d500d6 0x20a4437801b0c56 0x6a035c3f10037 0xfcc3d940d587e6) (w 0x6e606a87b2835b 0x1752127c5551571 0xe1434b427f85e6 0xac42d8428186fe)) (q (w 0xbe434b42b1854a 0xfc43fd430985fe 0x74c0d6430f8036 0xcc608789188653) (w 0x250c2ec84590e61 0x1d4c2368ca4867f 0x24221a1c2f90562 0xd0c34b835784e6)))) (q (q (q (w 0xd0e5448b0110d6 0x24221acc5551479 0x12fc64443898b1e 0xc7430385f5155a) (w 0x11b4388431d8036 0x125c318885b11c6 0x1ae44b58c090b6e 0xb7c43583bb0802)) (q (w 0x3212217c30f107a 0x1af4380840115ba 0x193c38e871506ee 0x10bc31b85b71812) (w 0x18ac43a830504ba 0x20a443687d905be 0x21ac439887710e2 0xd0c18782b9107a))) (q (q (w 0x10d463e82b0886b 0x10d6435834310e6 0x10c40418c930ea5 0xafc2b4823f00fa) (w 0xe7456e8795057a 0x100402386c90782 0x1a4c3808775168e 0xdf41bb844d0d7a)) (q (w 0x193c212871d0e2a 0x16dc2e086051812 0x10bc12e86370c6a 0x21d418e886f0d2e) (w 0x21b43ec82df0c56 0x21ac187857f1052 0x31f44b8423f907a 0x8fc2e18637063b)))))))) (q (q (q (q (q (q (q (w 0x21dc4358871086a 0x2aa211fc34310e6 0x16dc42d894b160a 0x1ae44b585cd092e) (w 0x170414d442f8572 0xeec31b86350537 0x15dc2be842f0802 0xb7c43786970496)) (q (w 0x10be00d83590aaa 0x252c218c2a70c6d 0xc2c439842f0b86 0x21ac4148343047e) (w 0x308a11fc30f107a 0x1a41498343854a 0x155c034c9a70b5a 0x2c02217c5bb0d6a))) (q (q (w 0xae4217443585a2 0x16dc522442f8d8a 0x115e2ec857d0b9a 0x21d422b831d0501) (w 0x25ac439801b0c56 0x20a41dd84010d72 0x10bc43982df10d6 0xc3e187883d047e)) (q (w 0x8fc18789811051 0x20f4435801b0652 0xc3e2cc8424847f 0xafa18ec3231005) (w 0x19ec08581b1074a 0x1acc46786691052 0x6b441e806b0ff6 0x32643ba410b8036)))) (q (q (q (w 0x100c1e0837d0f2a 0x1cec3ca41ad8802 0x153436c81fd0eea 0x21cc3a989530a92) (w 0x6b416882df05ba 0x21dc03587fb0216 0x8fc41e882910de 0xa044ba894280d7)) (q (w 0x18045228a050b82 0x2b2c618410b90de 0x8fc00d886f0216 0x1cd4603406b80d6) (w 0x32740dc410b8afe 0x682035c83d00d6 0x20c15f41ad80e2 0x8fe1b7878a8373))) (q (q (w 0x15e2140c7870635 0x198c0b04329884e 0x23cc161442f800a 0x1b72255c1b308af) (w 0x33c25681610cca 0x103c20984e0819f 0x844066828082c3 0xdac17284028503)) (q (w 0x41c49c8a3285cb 0xf1635783c48a0b 0x226a283c07f1225 0x10ac4cb4581892e) (w 0x21c046842e8b0b 0x166649a8bae8b2b 0x1094325c59b0c51 0x141e16e85068c9f))))) (q (q (q (q (w 0x1d72024c45b0091 0x15e2329c8670932 0x1a741ae465b8b26 0xdb407d89b48cbb) (w 0x199603984248cc7 0x1daa333ca3b0f51 0x1dba33dc9911662 0x1d8a345c991138a)) (q (w 0x1a7626b89dd01f6 0x3e434fc0910365 0x49600781248d43 0x1aa6305838b0c4d) (w 0x53a355c2df1135 0x2b942d646af8726 0xddc1e1821e8d6b 0xb7c478840106f6))) (q (q (w 0x1b6e44788868d93 0x1bf63af836f0e91 0x28d2387c4971139 0xbfc657471189fa) (w 0x1c7e16f8bcc8e2b 0xf12398c4171681 0x1cd619c829904be 0x15062a0853f0d8d)) (q (w 0x18522b6c8af0ad9 0x174a2aec55d0ab6 0x162c314461584ce 0x100c4938c588e77) (w 0x9cc05f478783a6 0x200e0c680ba8fcf 0x2ea0cec0710339 0x2e204cc06d0132)))) (q (q (q (w 0x18405d48878082 0x22be0a180c080c3 0x22c600580111809 0x219a465c0730331) (w 0xf7c0ce48f38c56 0x3b41ee819a91ff 0xe0e1c187fe9233 0x1ffe2e183df17f1)) (q (w 0x249e20784110fd5 0x52a4b6c98306c1 0x79c3a049718082 0x125c419498183be) (w 0xe2c30186269307 0x15ce11e85728c07 0x261e1b784fd0c35 0x9e24c5c42b0add))) (q (q (w 0xf2434b49a984b6 0x8fe11f87a09367 0x2716408836f10d1 0x3c00580110e25) (w 0x276e4c1882693af 0x28ee1ef83dd15e9 0x3c00580110df5 0x29860ef8792947b)) (q (w 0x1f94444885511bd 0xf841568c2291bf 0x2aa624b8866855b 0x542560c4970fad) (w 0x170435a4add872a 0x108c32746b5884a 0x2b960e3878e8c9f 0x492582c62b1045)))))) (q (q (q (q (q (w 0x71c3c642a5854a 0x2c5e1ec8c28961b 0x20da598c1c70f25 0x2cd64188833186a) (w 0x2d061ec83d50abd 0x2d1e0e381d10e81 0x2d1e5a38b690e85 0x2d8641380910f55)) (q (w 0x1e5a5b2cb871065 0x11cc1104b698386 0x74c0e6876e970f 0x74c0f28762971b) (w 0x7340e38760978f 0x1d8c0ec878497ff 0x16ec50441d997fe 0x222e4458a3c9413))) (q (q (w 0x21a251ec42b1129 0x20da5ffc7730a12 0x1d5c4584c058a12 0x22c6602876c8eaf) (w 0x30160e881e30ec5 0x30143a181cd0e7d 0x7ec17a840c980b 0x30a61e986da984f)) (q (w 0x252261ac46d15cd 0x166c29649498e6e 0x14b62ec89431692 0x2fd262ec42b1159) (w 0x24462e4c5f8b76 0x309e1eb8c2698bb 0x2272633c59704f1 0x10f42784c73914a)))) (q (q (q (w 0x3c0058c2e98f3 0x31f64fc8832985f 0x218a63fc1fb0335 0x9cc2bb4c83892e) (w 0x85c2da4c858496 0x23f647e82be990f 0x21ca3ccc79913ad 0x268a4ebc77f09fe)) (q (w 0x5d462949a38916 0x17b62f6875c9913 0x1c8a15bc2b708fd 0x45408f447f8572) (w 0x47e1aa869c822b 0x161a34ec3d11475 0x84411d45878ab6 0xa6e2b2829a8477))) (q (q (w 0x31b2283c1cf0a0d 0x8444c24565839e 0xcee2ae833a8e47 0x18322aec4cf0c61) (w 0x1836118863515b2 0x1cfa4c2cc430f75 0x109c4ce4a3b8a06 0x31b6315874a9887)) (q (w 0x18ac3b64c938eba 0x20a264bc781192b 0x7043ce4c9f8516 0xf4c2064ca18f7a) (w 0x32a654f854a994b 0x2342655c161109d 0x20aa38bcc070e2e 0x1be2656c82909fa))))) (q (q (q (q (w 0x2044564cb196b6 0x1d545b487b49967 0x32843bf4b47968e 0x32860e0879696d3) (w 0x12e452389cf1459 0x305e60b87aa945b 0x32ee57a862b0db5 0x220265ec62b1061)) (q (w 0x20ca660c82b0c56 0x331644d8cc38c56 0x227443984fd10fd 0x332e31588369993) (w 0xc2c6564ccd913e 0xc2e6608ccd09fa 0xcea656ccad106d 0xbec2064ccf9182))) (q (q (w 0x334e239853499a3 0x48c4a34cd58972 0x33661be8a2699af 0x336e3e8837d0ecd) (w 0x33765c68bc70f59 0x1d3266fc26b04ad 0x1c7c16141e383c6 0xfcc3de471f857a)) (q (w 0x131c20b4ce183a6 0x1bb446886c90a8e 0x127424f88c10d66 0x105e0d7866b0cd2) (w 0x1002198c11d0661 0x245c5e146898d12 0x2e92364c54511b6 0x236e250874d122e)))) (q (q (q (w 0x1dba479c8f3104d 0x2cac42441e383c6 0x1f444118ba50c56 0x338e55783eb07ca) (w 0x339607481f50295 0x336c3b98b2b192d 0x339e236853899b7 0xd8a087c10f0fae)) (q (w 0x30d210cc219042a 0x2cae5958ce98aae 0x285c22e8141017d 0x394021825704da) (w 0x12fc5ce83630896 0x219c4f68c530646 0x209c43087510c56 0x43c10c8b2b0162))) (q (q (w 0xd941be849719b6 0x10b41f98a270942 0x8946298cba81cb 0x1ac66b82210446) (w 0xf9407284f509fa 0x43e25f853681cb 0x20c437b862b112e 0x338c55783eb01ca)) (q (w 0x5061f986ea81cb 0x1e141f98721182d 0x77c0e9814107e6 0xfac5578ce301ca) (w 0x13f4276806a81cb 0x27c441d414189ea 0x17ec46c8497084e 0x21242fc85f50aa2))))))) (q (q (q (q (q (q (w 0x36407081410c56 0x208c46d87d101be 0x2b943d6426d908a 0x1d8c20b87608647) (w 0xdf43bc87650ee2 0x129429a4417944e 0x1ac36489fb0897 0xf940798417023a)) (q (w 0x1b264cf8750882f 0x1d9650b8cdf0179 0x16d429a85ef06c5 0x1224413862b10ce) (w 0x125c20b86c90eca 0x55451384a106ca 0x5d4032805900ce 0xfac136805f02de))) (q (q (w 0x16607283e5085a 0x2bdc0d8809110c5 0x256420086b30cd2 0xb7c0aa80590f76) (w 0x9b402f816f02ea 0x3941f2842d07d6 0x47466a8c9680b3 0x13b425c8b4e882f)) (q (w 0x13f4284806b082e 0x19c032805909ea 0x1661f283eb01ca 0xcc44fd84a511c5) (w 0x4543b387d70dd6 0x4560aa80f301b2 0x15442fd88e511b1 0x1b2667485f90bea)))) (q (q (q (w 0x100429f8ccf0d6d 0x1e4c31583c1128a 0x3843648827109a 0x1b262bf817d01be) (w 0xfcc364816b0431 0x125c24e849f022a 0xb7c513836506fa 0x3844718c82822b)) (q (w 0x45621681150dee 0x86606c83310ecd 0x12e43e6862b0df1 0x1ac10c814101c2) (w 0x16408a84fd0a12 0xf941f580e504da 0xfcc0b7878480b3 0x1bac0b58784822b))) (q (q (w 0x77c0e9811507e6 0xf94072826d00b2 0x2bdc432405987d6 0x1acc33481b10122) (w 0x14fc39840e58802 0x1f940728547091e 0x1bb41e0888910aa 0x39604881b10cd2)) (q (w 0x332420b8c7d16e1 0x31dc249837701ca 0x6c433486b307fe 0xf044cf88650122) (w 0x5d40b787bd0f3a 0x1514557815500be 0x20cc1f28847085a 0x226a072c3eb00b2))))) (q (q (q (q (w 0x1bec419862b021e 0x8662d28636822b 0x95c11383e10a6a 0xf04492836506c6) (w 0x17d43ce85fb0c0e 0x18ac44d816b0bf2 0x37c06c80e10282 0x211c07286fb022a)) (q (w 0x1641f5883307ca 0xf9402c884719c2 0x396147871a80b3 0x324a08ac4b10be9) (w 0x18ac41341418942 0x1661f8805884af 0xc8c0ef81d30f09 0x21140e987ba84db))) (q (q (w 0x1f440e986ea8647 0x128448b875e8663 0x229220bc49710d2 0x333425f853d08da) (w 0x227420b872507d6 0xfc4404441780b2 0x17c57b8c72893b 0x2444cf8868893f)) (q (w 0x1acc33481b100fa 0x212c24e82df0802 0x1f043d083c107ca 0x127c392894f02d6) (w 0x105c0aa83eb106e 0xf9402c884b113a 0x74c1f987c0882f 0xf9402c884b082e)))) (q (q (q (w 0x105e3a2842480b3 0xd0e62f8343134d 0x2c0224ec21b189d 0x317a24fc363142e) (w 0x20ea29fc9a7054e 0xfac1a146c997ca 0x1c961f8855700b2 0x12fc24e84731565)) (q (w 0x1cc602c87250a6e 0x1d1606f80e10bf1 0x127403380651215 0x157a3b2c0590e62) (w 0x127c580826f16be 0x3843a285f50c0e 0x1643b280df01b2 0x127e1f887250e62))) (q (q (w 0x1c960f381e50e7d 0x1d32389c1df0e25 0x7764c0878f03ba 0x267457384410aad) (w 0x452220c00708da 0x5ec29c41158c0a 0x1d96268814c8e63 0x292233ec1750cf9)) (q (w 0x2dca3b3c41f08f6 0x11a439847798246 0x23c416f892088d3 0x2dac10d8b809013) (w 0x26da452c43d14aa 0x118c4e748db8976 0x11be237873088c7 0x2b52398c47b153d)))))) (q (q (q (q (q (w 0x118c2a448e58a22 0x47e08f82a288c7 0x1cfa151cb291039 0x12e4523492183b6) (w 0x142c4978ad5139e 0x253e2818772928b 0x26060eb81e10e81 0x6a490c9210ec1)) (q (w 0x8845d84a1787de 0x126c44a4a55842a 0x5d45574ae58eb2 0xabe157807a955f) (w 0x228257bc0bb017e 0x7bc2a548a19706 0x5441a580f09653 0x26044904b2b829a))) (q (q (w 0x1db40eb878c9243 0x2d3e345880c9303 0x2d7e015802709e1 0x2dce0e781c50e81) (w 0x1ed25c0cbdb0f79 0x296e602877714b6 0x217441d81e70ea1 0x1dbc0e087ac8ea3)) (q (w 0x72c3b041c18f1e 0x10417d80c09707 0x313e24b882a980b 0x22aa5b6c37316d9) (w 0x1d52639cc6301ee 0x1c96392877703c2 0x220a63bc3e70859 0x8e41af4ccf8e1e)))) (q (q (q (w 0x7145c1423986e2 0x335624b88829707 0x1ed266dc43911ed 0x9b441f8797038a) (w 0x337e49681ae84db 0x338607481110299 0xff2671c5bb0b41 0x29b44e94ce985be)) (q (w 0x78c41f4ceb8782 0x102458041e38e4a 0xc9c4818a248813 0x2896530883a9207) (w 0x1e1247ac8f5108d 0x7045c1876303ae 0x298628a854e8383 0x2e0e3ac823d0e91))) (q (q (w 0x2bd2676c11b1539 0x2a32677c2f905fe 0x313c4194a8d81e6 0x196a679c82719e3) (w 0xdbc4f1465b8492 0x225411e881c93c7 0xafa67bc2df19eb 0x260a67cc2df16c2)) (q (w 0x4ec0cb4cfb8816 0x24b6496869e99fb 0x257a2a7c1f10a9d 0x24b267fc08105d2) (w 0x76c3a14d0181ee 0x8f44f14d038f0a 0x2896512885c9a0b 0x341e3ce81df10fd))))) (q (q (q (q (w 0x342644181d30f81 0x342e40a81d30f51 0x338a686c23d1a01 0x9bc19f48b7916e) (w 0x25262af8948867f 0x338e41d895f0f61 0x29b2687c8a918c1 0x16ec1784a6d86fa)) (q (w 0x2dce5b98d0285e3 0xb4403e8235059d 0x1a9c20181b306be 0x10b2681c6bd0ce2) (w 0x344e0488d1187e2 0x2a0268ac3e90f7d 0x47c3d44a81925e 0x8f44b6411f93ba))) (q (q (w 0x16fe2df8a4a9a2f 0x6a525c93109c1 0x2f3c4384d1987ca 0x1d4a5e7c7b31026) (w 0x2040d94c7198e2 0x347624b88809a37 0x244a68fc3f50859 0x153a690c08105d2)) (q (w 0x30b424b88810a26 0x31846884d2390ce 0x349e45481b09a4b 0xcb25bfc15b16fe) (w 0xcb6313836307d6 0x1fc12cc2590365 0x132406286c086c7 0x7412f8b7a8993)))) (q (q (q (w 0xb0415f80c900a2 0x19c434981b30362 0x14432446c18672 0xb0415f80c9003a) (w 0x19a4467869f0362 0x9942c3401d8122 0x100c36084008b0f 0x3140d746c18d7a)) (q (w 0x226a062c0f5026a 0x66405a84971602 0x6f4050886702c6 0x79c3ae80e902c6) (w 0x7943c081df0f3e 0x3d60e987bf037e 0x58e04d80950df1 0x3d40b181670379))) (q (q (w 0x77c3cf81e70eba 0x3d60df81d30f7e 0x1be40b1c473172d 0x1e7c07a810d0226) (w 0x7940ef87bf0f02 0x266436d40f583a6 0x26661eb83d30322 0x2dee07a83e91091)) (q (w 0x2e461382fb0db5 0x4e609c813b01da 0x225a09dc3870db5 0x2a7c2db85790e2e) (w 0x5c419783530bf6 0x54c44f84f51632 0x226c36d838713be 0x2664168830105f6)))))))))) (q (q (q (q (q (w 0x1e7c0c6807300e2 0x4ee1c6813a865f 0x2ec038832f081a 0xb4011802f1332) (w 0x5bc37c80270232 0x1d743c0884901b2 0x2ff436d432f8f3e 0x1c409d840d07a6)) (q (w 0x3b41e98c7e86a7 0x1c41a982fb0db6 0xbec44343538f3e 0x65c1eb83d30db6) (w 0x4e63cf83530272 0xd4e09d83db0819 0xbec36d80ed161d 0x309a1a9c353016a))) (q (q (w 0xd4c03883d719fa 0x1d743cf832f0272 0x7340e881c70f02 0x21240df8b7b0f7e) (w 0x22bc0cb413981ea 0x1c41eb8c27065f 0x301436d435385ea 0x30a238bc35301da)) (q (w 0x1c5c0a581970082 0x1b6a38bc3530276 0x4ec076819519a2 0x2dc65286da910f) (w 0x1c5c443814b0082 0x1d743cf83530276 0xfa43df81d1038e 0x4e407a8849037e)))) (q (q (q (w 0x103405b814a86a7 0x68205bc191031a 0x1c41eb8c27115e 0x25c436d471785ea) (w 0xf4e09d83d3031e 0xbec36d80ed0341 0x4ec05b83d3081a 0x71c3ae879f0e2e)) (q (w 0x3d442481bf03a2 0x212468a83530272 0x73468a40b781ea 0x3d442480b70f02) (w 0x6640a280c0816f 0x220209cc07301eb 0x2de0df80b70a9a 0xf6c4ff8a6d1091))) (q (q (w 0x1e0444f88750776 0x147c28e850b0c6a 0x226c4338d1d09a6 0x59c3df89ad08da) (w 0x2dc29a853702aa 0x1e209dc4cd09a6 0x5160cf819b03d2 0xd4e44789cf1a39)) (q (w 0x2bec44d89d11a39 0x2e5c236846710ce 0x2bec2c043d3911e 0x11b4233871790ce) (w 0x16a431b4887911e 0x221e4438880915f 0x226c4878b15113d 0x19a446086b3185a))))) (q (q (w 0x223c4338d1b0cd6 0x243e07c875d09ea 0x230435989ab13b1 0x25c61be866b0cd2) (w 0x25c453c8a691485 0x2b8c4ba889f06fa 0x21243c080f9121e 0x7f40ff81f90eba)) (w 0x2dc43a88870a9a 0x223c1e987bf09ea 0x110f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,117660227911766),(14,8377647825138995449960361045000223),(15,122406174417886809864421391),(24,128106460790951),(34,954875282531164297),(36,1049431081818857606),(44,9150666050926625734753),(46,111611974123661),(48,6309507128873035325576),(52,1085497267736494254),(53,117660630597718),(58,7564029863616033464461),(76,7637672708777528352904),(82,7084265876919165763648),(84,127007485845639),(86,13892968607),(91,16241279009),(98,708186330525489717430808944659),(103,34457485285851971472023562),(104,963817602411651087),(106,117660227723350),(109,98416425255046),(114,15168037003),(115,8523188491806907154567),(122,537319175689583336391124852876),(133,7627097171416228316220263823319101),(135,16308715667),(138,133605092925618),(143,963870386419859479),(146,1026919682631098536),(151,963870386017198219),(153,1482931),(156,537327940992084865259563851921),(157,1089990421130748018),(160,1089973374069645409),(162,505136361888353159748890296458),(176,188022327369750),(177,10671595659),(195,14564368572),(196,8892195438572791496860),(206,6936754982421794078865),(214,6936754982421794029713),(220,11142189231282564972561),(224,864778000343957537),(236,711654513232846881),(238,864776900026572833),(241,1008911879848984609),(266,91819019944070),(267,94018043199622),(268,15235375292),(269,124804368777350),(270,16712097980),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,99515601338502),(281,23757471843),(284,11437526317883373985814),(285,247607957310063223079140941863),(287,9150404801458388541468),(288,10846928735012546469894),(289,10847144912192706764806),(295,8966158068998334627974),(297,819750800968704134),(298,1035927981531660455),(299,113262180851790),(300,14508844018487257410486286),(301,1035927981531652230),(310,1008911880251736097),(319,132506990272657),(320,282270278373146871828672757766),(321,1342104577746755594),(322,127004197142558),(325,9150422813659485626426),(329,837765199746654346),(333,1103515515275239590),(337,1080977172481572918),(338,1026919682966642856),(340,9150404799260976144438),(341,1008923974476701785),(342,8892195438572791562396),(343,918831641232777354),(344,13557440685),(345,61661120465599488792330378),(347,130302598029450),(370,11806208971389213605905),(376,16174817455),(387,1080969475564880016),(388,8892294512816187121750),(389,9150675054829426393177),(391,8892380107599735521449),(394,124258706997422),(396,11289920813158069854226),(397,11289920815357093109778),(398,133605830877331),(400,1117015867252736089),(401,8486367051903113371681),(403,837769598330101906),(404,127558852329543),(405,1089971177462849682),(406,75263602214811197378969750),(407,3813551096499689358700880822673548),(408,58034269170230913495998497),(413,7626485626920758319577906935300162),(415,9187573055373639557289),(416,932325396946477086),(417,132506319274158),(418,8597218685024632193230),(423,1121523863249158325),(425,73148018941999132737151055),(427,16174686377),(428,133606166421685),(433,14508844018487257410486289),(448,869296444452053046),(449,65288746528717261354746001),(452,16175128745),(471,133605831123131),(473,136905506963638),(482,247606446115881701997610811420),(489,1089990417506869362),(516,16174817441),(517,16712081601),(523,9150670554529273643208),(529,1121528264047395029),(534,1425454),(535,163425615864559321056148537350),(536,15839109291),(538,1974321),(544,8929156479064548163719),(546,1008919576833032222),(547,8486470663288824971407),(548,126458200187080),(549,1654867),(555,1292558934397468686),(560,181424519471114),(561,1026944424528699595),(562,132505044361386),(564,13758849163),(567,13893066891),(575,1080969473349263407),(590,132500950171782),(591,1117019163707097185),(593,247617025176151133020431597584),(595,1121521666105204940),(596,132506721919145),(597,14206428078128464511811598),(598,1522279351851835410),(612,16617236399593237087901235419493253126),(629,972895731307823254),(642,26296202859679909463449626),(643,2398346971400487747601),(646,1679547),(651,1040450275608289415),(656,1121521666105114777),(662,616567590146598210915469172888),(669,6936750478822166659216),(671,1085491767695327406),(672,123314123386407213708361757),(673,30226576963107594317611036),(679,123709554942097),(681,15838961803),(683,16242229475),(684,3579060201952221806617),(686,15839437011),(687,124806650757288),(688,16711983320),(690,2398328957001978265617),(694,31435871654537908059422734),(697,108202698242195238399959087),(704,1090003058870198351),(705,8892199937224012447774),(706,108202661326189092844003375),(707,297137347494716231541116469282),(708,2434166482744992868098160277864488),(714,1602473784304346536324238242103311),(716,15237406969485557424159),(718,1117024664621465800),(719,1080992019110232232),(720,9150670557827942875336),(721,1117024664621220008),(729,1121521666105204923),(732,32946918275615548856664098),(734,16174915754),(735,16174891181),(743,31435871654542306642878486),(748,136905507012792),(750,931039112868091513011654033446),(751,13893214406),(753,7626953570371634206016490371997718),(757,117570471193471488694116358),(758,8929151952371149299727),(760,10551785325185745502233),(763,819754099772031030),(766,13872496542212319518776),(767,1675403390463148084),(769,1121529912375025817),(774,9150675064174335721653),(775,1117027414004367540),(778,1085497268139008167),(783,1008905284121591904),(786,963853886832238615),(790,27381350458),(798,14351864145614343323654),(799,1008893738108371040),(800,14499438098204019736582),(801,14315123789751604543522),(802,2312442300355490579888528234397714),(803,14942159955973048975366),(804,15089733908562725388294),(805,1121515067961442473),(806,3449143),(807,616566683599825468032627966121),(808,3514655),(809,1089984369185931361),(811,14499591230488700059682),(812,117570471175457090184601610),(813,1121523314097250473),(814,1589801458478759958),(815,3449113),(816,3547417),(817,26296534923593984359268377),(818,8412670170694258139277),(819,7600878300365559554063),(820,3383583),(823,2810177),(824,3547423),(825,14794739135668052885538),(826,26576044090),(827,11142297321521979711530),(828,26844479546),(829,1116992773347090489),(830,13892837515),(831,3186983),(833,3186987),(834,1085497817626738888),(835,3252579),(836,19647258394225192691089440),(837,1116998270905163831),(839,3481903),(841,3547439),(842,3186995),(843,963869287847886934),(845,3055923),(846,103915124400186),(847,10551893420373096783894),(848,86441406191725022686732313),(851,3547447),(852,136903694655641),(853,8929305058262517162031),(854,13872496542762075086873),(855,75263602025642968384438408),(856,80273610948675),(858,1026944974083186888),(862,3547457),(863,16175087821),(864,71946493676246668789299004826024402958),(865,3285347),(866,16712081639),(867,15052993570294320398402),(868,8486466157489234174016),(871,3383631),(873,3481935),(874,3514703),(876,1026944424662892697),(877,1089970077414260850),(879,9150593972441799458873),(880,3449175),(882,3514711),(884,132505581273289),(885,711649014735487006),(887,36574286124867380446691360),(888,3514721),(889,123709554892945),(891,1035908187906162790),(892,1089951383434608754),(893,1080944184179867760),(894,9150404794861318774800),(896,3383655),(897,3449191),(898,1400676665629884454),(902,7896044219949998620695),(903,1117024657037074511),(904,596758430023459518457370312736),(905,47153494035810483368894497),(906,132506654679185),(907,73148424779377059153461345),(908,1998909),(909,15167996043),(911,747778050492341194612722188326),(912,16308740243),(913,2028404386284037923462673126735878),(914,1008889889078911009),(916,1896081971361808440),(917,299616552525258930575983132742),(920,1117025763059146955),(921,8560109002096946831414),(922,247606446115904219445924741148),(923,1026919683100868776),(924,11806208973589243494429),(925,1121528813870317752),(926,136905507012824),(930,133605830647955),(931,15839109277),(936,8265069192107898028065),(939,810742502202146832),(946,65289853522512868277403784),(947,133056813514957),(948,1417373),(956,8486470661088258187398),(963,240186664156269352916145717279),(964,1090003616613032137),(972,810742502202245148),(978,4464634531228745654297),(979,1008911880251637793),(987,12953460790),(988,1679548),(993,1121523865061089449),(994,16926990841650492131713038),(996,819735405792378934),(998,837749804301860922),(1000,864771402066083904),(1001,126458200187085),(1003,927821796849270862),(1005,14315123807345938333762),(1007,1008886590141939808),(1009,136905507004598),(1011,8596943934656338837640),(1013,23879015370781403396653070),(1015,1040432130444902538),(1017,1121523315305275561),(1018,534854176828936409132123234440),(1022,126458401571023),(1023,136905506529437),(1024,1974377),(1025,48362825760364177378099336),(1026,918845935957803149),(1028,34154552733070276633559054),(1085,1035926881885814886),(1091,8929201530455930937458),(1093,1080962878159519856),(1097,1116991675178483832),(1104,73450766964290252902662348),(1105,9187406391946964574286),(1106,8523368657784717525126),(1107,1117024664017289336),(1108,2629919),(1109,1445673074652561430),(1110,26599578080260235488075790),(1111,13624639659),(1112,9150422813660022513722),(1113,1121523865061171353),(1114,9150621011627119288416),(1115,1117025214175707324),(1116,6420237140058287759494),(1117,13892968593),(1118,2941215),(1119,1292568830941724704),(1120,3449209),(1121,133055269781590),(1122,1445722008624889912),(1123,36574286156377732283760672),(1124,118761685901447),(1125,7563885732483294199953),(1126,1026940026482163865),(1127,3383599),(1128,13872496542763753201752),(1129,36573843362457421347078166),(1130,1121529913180627159),(1131,36573843430029008950460454),(1132,36574286196931022469922886),(1133,14429937811),(1134,1080950781651984414),(1135,594245071879327059109264850984),(1136,3481959),(1137,1720527),(1138,74962330067183108917747924),(1139,127008023109834),(1140,133053121257526),(1141,1654811),(1142,1695883),(1143,118211392708743),(1144,11806425149669892284448),(1145,133054732910670),(1146,8855301932278463569979),(1147,8412683683694915035271),(1148,7121262966551994310710),(1149,11437526296992653131814),(1150,14508844018487257410519054),(1151,779210707002671249),(1152,10551974489564368805902),(1153,4381461043096104420541146531512456),(1154,1085497817962438868),(1155,2629947),(1156,1974504),(1157,16174891178),(1158,15101075609),(1160,1121523864993988761),(1161,19647258394216945615552526),(1162,103914385440826),(1163,13892722827),(1164,815239504021635225),(1165,55314591967526261657600136),(1166,4464548965583463874585),(1167,86322065752122),(1168,702645114417717281),(1169,3383607),(1170,36574286084320138514333728),(1171,2914887322415409610766),(1172,19647073926779507122053142),(1173,2810167),(1174,195611453197918226425913270294),(1175,229),(1176,2810143),(1177,26599578080260235488083990),(1178,3383639),(1179,3088727),(1180,1292563883072307222),(1181,1292563332980850710),(1182,2810191),(1183,9150548936445525671993),(1184,10336002195),(1185,136905506881720),(1186,1117016417210392776),(1187,118761685434515),(1188,9187573048773214306472),(1189,133606502359210),(1190,19647258394225192422604814),(1191,7600743172038122463310),(1192,2744607),(1193,16174915760),(1194,2941271),(1195,8560329705972183711912),(1196,8486340029205837258813),(1197,8929061886975671803965),(1198,13208413754460270542886),(1199,19647110820264355939139598),(1200,14508844000472858901004302),(1201,1085494518957547689),(1202,8486340030308973068315),(1203,16711983288),(1204,132505715417264),(1205,3481969),(1206,16624574905800796888285198),(1207,16175014089),(1208,10588976081697312604185),(1209,127007485706375),(1210,1121521666642092236),(1211,118211392684167),(1212,1116998273120780461),(1213,1026938926702100680),(1214,968387732895285383),(1215,7969898772231695442056),(1216,6862891440529069260833),(1217,1080966171660509242),(1218,8486430102296889712670),(1219,113643491624268673533354039),(1220,1693488165703065656),(1221,13208332681419566997542),(1222,16175169585),(1223,19647258394225192691040270),(1224,1116976274834137143),(1225,1851531),(1226,14094393503),(1227,13208332681418425950255),(1229,15167873163),(1230,13893157006),(1231,1695886),(1232,15167774859),(1233,1080972771884908641),(1234,13872496541113814548536),(1235,16175087786),(1236,4706088536082561923127191480107142),(1238,1999089),(1239,7084261359569871495198),(1240,118211057508499),(1241,64684505060910222651138134),(1242,19647258430258388293386262),(1243,14094393491),(1244,1933493),(1245,132506990731465),(1246,14094557338),(1247,1080959577744744497),(1248,1080943079768596527),(1249,15100780689),(1250,9150512902143969075257),(1251,1094492920508293259),(1252,1040449725315760270),(1253,1080969473349509184),(1254,118211594494102),(1255,1026944424662982860),(1256,15100797085),(1257,10551803340134145040406),(1258,1026940026280837319),(1259,8855401009271242760281),(1261,1080977172749623354),(1262,963870386016215063),(1264,151046518514938761147261861910),(1265,1042418959786412277015595376678),(1266,1933373),(1267,15839469781),(1268,977398780709625990),(1269,133605160050838),(1270,1679514),(1271,16309199002),(1272,1695942),(1273,1121530462063894697),(1274,136905573990569),(1275,1400655221998616608),(1276,1080982122229792827),(1277,26599578134303431016529942),(1278,16309215434),(1279,10551929440923711389721),(1280,15101075601),(1281,134156727935186),(1282,1999021),(1283,16926990841650492131688462),(1284,132506654875817),(1285,1445722007819452472),(1286,1851597),(1287,16926990841650492131721238),(1288,36573216146123571549315086),(1289,53199119357155448965939336),(1290,26599578080272879938953242),(1291,117659959287894),(1292,16175136973),(1293,55616491349509745386070151),(1294,132506319446221),(1295,8560329705974532849870),(1296,118761685926023),(1297,13893189767),(1298,8265069192108703334433),(1299,299615645461891771489036132384),(1300,1843233),(1301,1843289),(1302,73450730070807053285834952),(1303,16711950551),(1304,15906521293),(1305,10551929453568162258970),(1306,72846488039968136470396960),(1307,13208413754460270772294),(1308,1121523315976634537),(1309,5608458783280471924752),(1310,8855473044873370263623),(1311,1040455772629491847),(1312,15503843529),(1314,16712098028),(1315,1720525),(1316,133055269994698),(1317,1292580927314640918),(1318,1654957),(1319,134156593365165),(1320,11437373169657520209951),(1321,16309387477),(1322,74962256293718157952106630),(1323,136905372827879),(1324,125358554308808),(1325,1008893188151312417),(1326,36574286084320138514137113),(1327,10551893412126692425745),(1328,123709487841433),(1329,96718234826095207838384153),(1330,1261651),(1331,679963),(1333,26599578134303431016529945),(1335,14295728282),(1336,16376094877),(1337,118761685827607),(1338,12618009843415447429145),(1339,113650833504966254321401888),(1340,12655011418502538395680),(1341,2271889873848535090615370251567138),(1342,1121529911972421813),(1343,11437508310082001494038),(1344,1121529914053001416),(1345,614427),(1346,1121526064889823432),(1347,680011),(1348,1974453),(1349,136355684122836),(1350,118211593429015),(1351,118211594018951),(1352,16376537293),(1353,14094147731),(1354,931039717331005828323848421448),(1355,972895731106177177),(1356,16175169709),(1357,70427898814747242860322966),(1358,1040450275608019079),(1359,136355684122841),(1360,11806353092076122865689),(1361,1085494518957547718),(1362,132506990485703),(1363,132506721984657),(1364,1089984367172657249),(1365,133605831139541),(1366,133605830860978),(1367,1302667),(1368,1286283),(1369,133606837739722),(1370,7564079388915934544008),(1371,118761685434439),(1372,8523413693231168536710),(1373,851282595832750218),(1374,1532043),(1375,127008761258150),(1376,7600716159789227188321),(1377,133605830910133),(1378,132504104345705),(1379,15839273117),(1380,1532077),(1381,16242098381),(1382,15101075613),(1383,15101255881),(1384,1261643),(1385,16711639221),(1386,1117025763797401800),(1387,16175079625),(1388,136355684163789),(1389,13097638680886774136866),(1390,41210449345230768672792641907717226632),(1391,14564368591),(1392,127008023109837),(1394,1080990364070625359),(1395,1017924578943811722),(1396,16443416783),(1397,15168299147),(1398,1117025213773193430),(1399,64383048328715367900954771),(1400,123616834470152191827386402),(1401,10551929453568162258958),(1402,837768498281513018),(1403,61661120461090940959932552),(1404,133604220297363),(1405,132506453745868),(1406,1117015867454570701),(1407,851282596369686674),(1408,1974448),(1409,16174817425),(1410,105565599457344),(1411,1121523315305160857),(1412,133606837870803),(1413,1042470036902331519248535846944),(1414,6862891410292029530143),(1416,16308994229),(1417,133606502006965),(1419,16174817453),(1421,716156463526002742),(1422,116009685147786),(1423,837756402579759239),(1424,129755929501835),(1425,927841586380546102),(1426,6715331001493094449206),(1427,819734304602578998),(1428,123709554942105),(1429,534854175943384603354314457224),(1430,1080987069697146934),(1431,1080963972637253686),(1432,7600761173241753772063),(1433,927841586380193809),(1434,931005871798895159290219675704),(1435,1080977172481187894),(1436,132506721837201),(1437,1445681871819456526),(1438,123615100291544634567647238),(1439,117269494144196338226946082),(1440,124807523311784),(1441,113813212225681),(1442,842261101785809043),(1443,1008893188419747873),(1444,133605831155925),(1445,108863865602102),(1446,15839223965),(1447,9150449851754151936057),(1448,133606166700245),(1449,100066296332342),(1450,132506990272683),(1451,113813010899115),(1452,100067302621214),(1453,1654931),(1454,16376045725),(1455,118761685377159),(1456,7600896314764337471503),(1457,1999053),(1458,8855274904080005603375),(1459,7084252339176946802713),(1460,8855148809893817745441),(1461,972895730300936330),(1462,571996609764109550677863374870),(1463,8966135548799832473746),(1464,8486470663288824971398),(1465,711654512695713825),(1466,131956429406352),(1467,133605831139506),(1468,8966135551548611543186),(1470,8523413684433464967302),(1471,160950038533970314825782403086),(1472,1080950781651836958),(1473,8486322008206566809616),(1474,15168299178),(1475,111611772813446),(1476,1974501),(1477,11031603344631304355874),(1478,864774697848676383),(1479,128107534688406),(1480,1445686270402904102),(1481,8523413693231168536719),(1482,9150666052579047956630),(1483,13557293213),(1484,123155973406774),(1485,8486511180284925698087),(1486,1094500067468443802),(1487,1026944423790117017),(1488,15100797073),(1489,837748703112060986),(1490,927847083938684992),(1491,1080987069697228864),(1492,1008925627905581208),(1493,927828394320977935),(1494,1008911877231206464),(1495,12617969311018801094687),(1496,9150666051479267508390),(1497,1008893185533534238),(1498,1080987069696950302),(1499,1008923971859169359),(1500,1080990361252012111),(1501,7600896314770914394139),(1502,8855274911783164182555),(1503,160949132097932079029763121166),(1504,26296202859679909463449614),(1505,1080977170870575134),(1506,827016490278240978391219650574),(1507,711652310518341665),(1508,7600923311624432263215),(1509,911186135677808726171221499951),(1510,7600923336362504347663),(1511,38219645765129442846264554911344803854),(1512,7121168378859754864656),(1513,1080987066475077662),(1514,927843785403801658),(1515,927828392240463889),(1516,810742502202261534),(1517,711647913545687070),(1518,864790096045736000),(1519,1008911874949382161),(1520,1695879),(1521,133606166544550),(1522,8486466149785069477952),(1523,133606233923750),(1524,1008919578712080442),(1525,7563957798873827778696),(1526,16175136944),(1527,73450730012249808406995078),(1528,1080977173152276544),(1529,65289927304997658451706002),(1530,1062973769357050028),(1531,927825093706129432),(1532,136905507045564),(1533,7600878270131204579382),(1535,9150512885652569923662),(1536,8892141388779454971934),(1537,15101263905),(1539,13577348635934797389872),(1540,111225640025577860217970735),(1541,8892141388778314014750),(1542,65289410570967669760229521),(1543,123709555220625),(1544,7490215850328657715346),(1545,136905036882101),(1546,1121528809910419486),(1547,133053390503966),(1548,136905573990581),(1549,16376537276),(1550,16711876789),(1551,14094393501),(1552,133606166700233),(1553,16174678189),(1554,6715326496793754263686),(1557,1117005965339533329),(1558,1089984369185931377),(1559,1026919682631073959),(1560,136904500322508),(1561,9150548930945954291766),(1562,1017927327722881162),(1563,133605160050823),(1564,123615100178952994481725446),(1565,13557522589),(1566,123314603015258981706301506),(1567,5829869268256850755614),(1568,13208413754460270772262),(1569,13892698183),(1570,4464580488031405129753),(1571,123709554942109),(1572,927840490828922958),(1573,8486430115490425069607),(1574,9150620988537844391975),(1575,1008908578696323130),(1576,1085492866602860712),(1577,16309215386),(1578,12322780866295170981919),(1579,100949106358957323512569887),(1580,11437373169657520111647),(1581,3367548648892260790728930442054176270729756678),(1582,255042247670909137507758366745),(1583,1085491767493902508),(1584,11806425149670160719904),(1585,11806208974138932191257),(1586,11437247068317056942099),(1587,75264524430413293931511944),(1588,8265069139324829949967),(1589,23878056036510077672480790),(1590,102264246001680),(1591,279794095952431733781381193750),(1592,7895918111459421577231),(1593,19647258425742143007178777),(1594,15975317252734481530905),(1595,1581102),(1596,1040450275608486038),(1597,127008761258023),(1598,1080982122230399088),(1600,1695759),(1601,1035941171577012321),(1602,1040455771018895529),(1603,1017924576259162246),(1604,133605092483211),(1605,124808126873734),(1606,6044886001461046055642087851098151),(1607,127007485730951),(1608,1695891),(1609,133053390389264),(1610,102264782872600),(1611,133053390454808),(1612,15100780697),(1613,15839371434),(1614,963817603619627039),(1615,9150548933144977547322),(1616,8264843959342521901081),(1617,1008923971859169297),(1619,132506654941360),(1620,1117025764334379168),(1621,188030850195478),(1622,9150593984536695742522),(1623,132506654736553),(1624,1089982169760186482),(1625,217903743965704379781087436817),(1626,125358554284220),(1627,1974460),(1628,125359426732185),(1629,1089973376486047912),(1630,126456320385126),(1631,15100747921),(1632,133055940870240),(1633,131953878524016),(1634,133057014612080),(1635,1693477163070554168),(1636,9150666047630171045977),(1637,136351925076083),(1638,136355683713144),(1639,1117024664016584783),(1641,1720459),(1642,1117015860944183375),(1643,118761685704851),(1644,299615645461891771488432029721),(1645,8412683683695116361863),(1646,864778000075071521),(1647,16926990787607296603275286),(1648,65289927079803932852248712),(1649,4178651795082777512440015679045646),(1650,55616380669045303061651592),(1651,1695898),(1652,11806425149670160793647),(1653,19647221536757595215470614),(1654,1040450275608043655),(1655,8892168412026620747834),(1656,1080987068354125882),(1657,1080987069697179706),(1658,8855473083357954695207),(1659,72544035498842526474166311),(1660,6125797787819870336855373083172906),(1661,9187347845696530800698),(1663,279798327561762279809043578897),(1664,195611453197918226425913270297),(1665,8782716688776668839248514517295126),(1666,1042418959786412277015595376687),(1667,8855446047466539458593),(1668,9150593953745940783137),(1669,8264961087019841667105),(1670,255039526444008785631066185753),(1671,10588940040805330313248),(1672,1499182),(1673,100610615795727),(1675,31131869222130632009891854),(1676,117660697706582),(1677,10551893412126692392977),(1678,1089994262777307215),(1679,1302574),(1680,279798327561780294207553060881),(1681,75264561463529521802002545),(1682,11806740428032691372064),(1683,1445673074652561422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c4e785130e61 0x1f424587168e63 0x1cc444080b70366 0x223c23d842508a6) (w 0x23043598a768e2f 0x201a487c66b0cd2 0xb441f889690d56 0x150a355c0b70806)) (q (w 0x18642a38477098e 0x1adc35d88c10de2 0x1c5c07b881f0d56 0x215c446837d121e) (w 0x1efc27a817f016e 0x227c398888107a6 0x1e0409d8425089a 0x223c54f847b119a))) (q (q (w 0x13426446ab910e 0x6bc09a8137002e 0x11dc33886611202 0x3dc30c86ef0e5e) (w 0x18d440f85fb06e6 0x1aac42483db07ca 0x1094466844d0f02 0x223c44f8a9f08f6)) (q (w 0x2dc3f48857111a 0xf4c3df813b09ea 0xf4e44387311102 0x223c1e98467094d) (w 0xd4c43343d3910e 0x100c39a840086a7 0x19a434786b30582 0x2440d888fd0cda)))) (q (q (q (w 0x27c41a944c985be 0xd4e4478afb1136 0x17043dc81910901 0x292429c84e306a6) (w 0x4ee09d83d30a6a 0x2aa41a9c0a1133d 0x12062a4888087a7 0x144c47246ab892e)) (q (w 0xc6a35dc50b111e 0x219a2ffc5ff0d36 0x1efa34dc49715be 0x2dc2a686a103e2) (w 0xff43598669185a 0x2b7c1dd837d10ce 0x18d443a889f0f02 0x22044e7851d0a3e))) (q (q (w 0x107c44782df0d36 0x26b444d469b89a6 0x2a8234dc4d30d36 0x193462c466f8cde) (w 0x114c4f847178cd6 0x5de0bb85388e63 0x6d239ac93d0909 0x163c20b48879496)) (q (w 0x105e20c841f1432 0x155a187c30f1211 0x30543e0488d8712 0xe4c1c5812491cb) (w 0x1dbc07d880c8717 0x266633d8b4e9203 0x10944e78459143d 0x1a860e586a09357))))) (q (q (q (q (w 0x188a4ecc3ed0859 0x2a1c2424623868a 0x19b437086d309c2 0x277e57981070cd6) (w 0x14dc22f81550fd5 0x171c3a34a1f8a6a 0x165c5c48c508e8f 0x30742dd8a991212)) (q (w 0x9d45028c489487 0x1cf430083b306fe 0xfbc3d8437f9286 0x1a34326835f01ee) (w 0x1fe462582df057a 0x18ac413827b051a 0x228c2d787731022 0x1f0c314886706ca))) (q (q (w 0x219441d8c490b36 0x21845428c131486 0x219c3158827141a 0xa242d7428d86fe) (w 0x219c3158827051a 0x72c494428d86fe 0x192c624492981ee 0x24a43b986a91146)) (q (w 0x1fe42128c4b05be 0xfac1f684231022 0x219443083ef0f62 0x219c3158827141a) (w 0x20ec52185c306fe 0xd2410e428d851a 0x9d452285c30abe 0xa342ab89430e7a)))) (q (q (q (w 0xdfe2aa837e851b 0x219c31583ed104d 0x2b24413442386fe 0xa341bf88670c56) (w 0x18dc2d28a488c97 0x31bc2f384e09147 0x1e4c35981d7126a 0x228c1dd83d107fa)) (q (w 0x219416f885b01f6 0x219c31588271076 0x1092451c7731022 0x109c45184370a1a) (w 0x18241b282690af2 0x28e458389f50c52 0x192c62485930fe6 0x219c315882715a6))) (q (q (w 0xa3421187f906fe 0x31ca146c8611486 0x271441d437f8396 0x140c07c84dc8847) (w 0x1fce0e589fe8c97 0x1b540da84d90909 0x1fe604881b489b3 0x21863d98c710361)) (q (w 0x327403583ef0f65 0xf8c68c48a387f2 0x2fa451c8a3107a 0x346403549c584de) (w 0x3561f780d480d7 0x246e01d81191235 0xe52502c17100d5 0x5321cac621069a)))))) (q (q (q (q (q (w 0x30405f818d004e 0xf344d94621806a 0xcd414f83c49367 0x257c33486b307fe) (w 0xd9407981b3140e 0x1f644368153029a 0x5fc1cb88131146 0x6c1f1883d04ba)) (q (w 0x30214fc07d0f66 0x5440368a3984de 0xa7c07481310442 0x1992534c1f50082) (w 0x9d4060866588ba 0x9c015815104de 0x21bc14f80ef14d2 0x1b1a14fc04103ea))) (q (q (w 0x186435984c7003a 0x148443b893f0806 0x123c43983090272 0x1cbc2a38493092e) (w 0x1f6443686c10dea 0x7d4451886f109e 0x20f411489c310d6 0x13d4502801b07c6)) (q (w 0x52c077852a8273 0x7d42eb827508b2 0xe4c633452b8082 0xb4416f88730a56) (w 0xa43fd885b0272 0x270c04e809f004e 0x6c1f1883d0082 0x19a4585452b80fa)))) (q (q (q (w 0x3a45a246f58cd6 0x7d402b8a698442 0x1ecc14f852b0036 0x15e02081f50182) (w 0x26411080e90331 0x2d43fd813910b6 0x14ac02b82d105da 0x1040fa807d053e)) (q (w 0x29a202bc7b3140a 0x24fc5138871191e 0x1b4039852110ee 0x21bc24b80bb10b6) (w 0x270c43581f51146 0x6c1f1883d0082 0x26617687fb00ae 0x4c401786650175))) (q (q (w 0x54c0a880ef01d2 0x21bc13782730132 0x2fc02b804103ea 0x26602b804103ea) (w 0x2644398309017d 0x15c020822903ea 0x7d44e281528133 0x26427a80570082)) (q (w 0x1094017845c8273 0x1b403981510442 0x2fc05d826f04e6 0x13d409c80ef01d2) (w 0x7d443780570132 0x67202bc0d50082 0x281400d80571366 0x3b40cd409983ea))))) (q (q (q (q (w 0x15c4d980990d2e 0x15e0fa8a050036 0xc1204cc349069d 0x2cea06ac229045a) (w 0x4e616f88f10122 0x24a20cec02904b5 0xf8c00d425b85be 0x285c06887b2853f)) (q (w 0x56432c43058ff6 0x1f643d98bcf0362 0xfbc40988a3109e 0x15c3ca83c30c86) (w 0xd9c34887750ca2 0xb044a6836d06d6 0x6c41e82df1012 0x159c45187d910da))) (q (q (w 0xf8c3fd8813047a 0x202202bc3050036 0xb941e1821f06ce 0x1f64436883d129a) (w 0xb0446786b31146 0x56432383e305c2 0x32442787d90036 0xb04348865110c2)) (q (w 0xc145e78103047a 0x1fec02b875305c2 0x1ecc40988a30ace 0x128464c886a85cb) (w 0x2f3c08f82e50f2a 0x1d4c17085671146 0xfbc18287fb00ae 0x31ec40440578036)))) (q (q (q (w 0x28341d7893f084a 0x228c00d85550fc6 0x15c43887fb10de 0x1fec068829f107a) (w 0x18d2068ca170f66 0x11b45748539075a 0xb94520842485cb 0x47c1b6895e85cb)) (q (w 0x1ecc40988a30eea 0xd3c65f8bb6869f 0xc1428682e510b6 0x285c02b887110de) (w 0x1fec14f883d05be 0x38c19540578036 0x3445658cb885cb 0x15c638834f10de))) (q (q (w 0x1fec41e82df142e 0x15c3a98ca3053e 0x34629286f280af 0x42e2fd85b70215) (w 0x15e00d83ed00ad 0x1a5a131c26314f5 0x18cc1e583cf0712 0x15f446343058b76)) (q (w 0x21dc49f838985a2 0x295c22ec5d50ba2 0xf8c41e83050bf6 0x16ec00d85571146) (w 0x1742182c05710e6 0x11721c4c5d50712 0x20f445186970c16 0x21cc2dd86330bf6))))))) (q (q (q (q (q (q (w 0x6c34b83cb00ae 0x2424144827307c6 0x15c43989a71602 0x47a144c01b060a) (w 0x18bc1c4430587de 0xe2222ec5fb1146 0x165c2ec452b9146 0x15c4398365127e)) (q (w 0x14aa2e8c29f0512 0x2fe42fd8877127e 0x21cc1e785c7149e 0xa7c41e828900ae) (w 0x16ec29546598036 0x17ec3008877127e 0x20f4144805710e6 0x1a12295c635053e))) (q (q (w 0x9bc26685d312d2 0x165c2ec873d0bea 0x2a4436c45978c02 0x3c40a7814b0416) (w 0xd3c07984bf096a 0x9c43a98c710aca 0x12a42eb82d10612 0x15c439886f0bea)) (q (w 0x1fec1f787b30512 0x17441e883a907da 0x196400d83cb0d2e 0x3c614f883d0a56) (w 0x15f42c78d0510e1 0x165c43b845d01e2 0x1a5c2e883ff0d6e 0x14ac1dd83cb0752)))) (q (q (q (w 0x20f41f687fb0cb2 0x21bc40988a3053e 0x6c144805710e6 0x13dc27d86c68037) (w 0x3c624a8c3c80af 0x14da105c5111289 0x222a138c5351822 0xffa144c3cb079e)) (q (w 0x4ac37d429f9156 0xdbc41141238246 0x2e3441f4309906e 0xea616f82bc869f) (w 0xb3a22ecafb1485 0x130c25644958b52 0x1d72254c4df09c2 0x26aa1e9c4a107a6))) (q (q (w 0x29243b385a508da 0xf4c44086bb153e 0x13d434d8a27112e 0x207c424836f111e) (w 0x18441f983f5085a 0x2202256c3e9016e 0x226c256854907a6 0x21d454b878087a7)) (q (w 0x133c49284fd0a12 0x18dc54585fb0776 0xdbc30880b7135a 0xfa442483f3103e) (w 0x120624083d30b76 0x2dc256c5bb1469 0x21241f9881f06de 0x120427a83d307d2))))) (q (q (q (q (w 0xf4c362889e87a7 0x130e1fa83428903 0x1206240855707de 0xc1c44d854f1a39) (w 0xc1e1f483f50902 0x347227dccbf1a39 0x223c233852b92ea 0x120444d83d3113e)) (q (w 0x15e469189e88b2f 0xa94003859304ce 0xf4c44f888f0526 0xfa406a83ef1136) (w 0x1746158848107ea 0x99c2e089d50af1 0x174436d85b10b26 0xc1c34d85970562))) (q (q (w 0xf4c44f888f01aa 0x21241fa842d0902 0x14aa133c48307d2 0xf4c44f888f0b82) (w 0x2f2158c4811136 0x94c2bc4045808a 0x27b4253804513d2 0x1c04a855300b6)) (q (w 0xf4c44f83f3111e 0x212434d82670906 0x16c41fa842d07d2 0x293414985970562) (w 0x18c430e85970b62 0x227c15883f507de 0x120444d8c2d07a6 0x1aac44d40458906)))) (q (q (q (w 0x16ba022c0450902 0x30d202dc637054e 0xfbc129c3f50cfa 0x6ec22086f884cf) (w 0x11b433e853916b6 0x11443383ef07ea 0x10041ce8676808b 0x1aaa183c6bd0d26)) (q (w 0xf4e4ad813b8276 0x1142ab826710ce 0xfa442484811136 0xac4355444187de) (w 0x1104344827b0b5e 0x155c05b826710ce 0x207c0228897047a 0x226c42482df07e6))) (q (q (w 0xfd421683e90902 0x122c0188494808b 0x28c2eb85d50912 0x2422018c3f105e6) (w 0x30d44f885570ae2 0x2c02018c9170062 0x28046164267858a 0x288c16588b88563)) (q (w 0x11b42d88031133e 0x263a018c5bb008a 0x1002220c8fd073e 0x11041ce83a51a4e) (w 0x26e436d44818122 0x2dc240880705d6 0x16ec41a80450f7e 0x9cc168803110ce)))))) (q (q (q (q (q (w 0x1832018c9091602 0x101c1a186db0f12 0x21241f3840b162e 0x2c0448482730062) (w 0xac5ad82208063 0x27c44cf846d11da 0x23b40158cb084e7 0x219c4f8899f08da)) (q (w 0xac2205c58105d7 0x120c158449588da 0xac44cf88668563 0x14e45ad817d00be) (w 0x102c4408acd092a 0xac601880451136 0x1e7c44f890f13a5 0x13d44ba80f706da))) (q (q (w 0x1534355878103fa 0x125c6168881197e 0x207c43380b7111e 0x1204205c80707e2) (w 0x21240228c17016e 0x2834018889b0562 0x102a24ac867106a 0x11460b849505be)) (q (w 0xc444d82b11092 0x1202205c835141a 0x2d5c573449585be 0x102c23685b515d6) (w 0x2ac0538c8a8817 0x29e236840b0912 0x11040d8839d1a1d 0x554640852b85be)))) (q (q (q (w 0x11b405388070a72 0x11460b8835016e 0xc444d82b11092 0xdfc27d8780814f) (w 0x1606174875d0ae3 0x5ac2d380e70df1 0xeec4ad86371562 0x102c2ab81550b02)) (q (w 0x125440383f1103e 0xc444d80a710ce 0x11460b82b11092 0x39e1688835016e) (w 0xeec31b85a50a71 0x92465d45938816 0x16ac2d282cf1372 0x56c3cf87690a72))) (q (q (w 0x155c07385930b02 0x201c1f8881f0816 0x226c0538867092a 0x305c15888490062) (w 0xb4441a80b7008a 0x277c2c8832881cf 0x12dc43a84251516 0x14e429b85a50976)) (q (w 0x27b42ab80b7111e 0xb3403e83f1103e 0x39c04b809d0436 0x125440382e90eba) (w 0xc444d80a710ce 0x11460b82b11092 0xb362058835016e 0x5540b5895b0ae1))))) (q (q (q (q (w 0x25c04e821b059a 0x102c174875d01ce 0x125440383f1103e 0xc444d80a710ce) (w 0x11460b82b11092 0x1d7204bc835016e 0x1e043348a5f09f6 0x2dc200837f0d66)) (q (w 0x207c0aa83d301cf 0x219c24a880707e2 0x2124018889b014e 0x2dc0228c170562) (w 0x1e7a166c097106a 0x164c073815b0276 0xfc440f8097059a 0x29c4338495100e))) (q (q (w 0xac442480311136 0x20d402280b7182e 0x25e06c89408063 0x3032053c3e30561) (w 0x25c43f940e783ea 0xd5c580413b8396 0x20cc4718bd48563 0x20bc65a42cd8b76)) (q (w 0x27412382ce8653 0xd5e24b8cc0859f 0x134c41383d38a92 0x102e2dd883315d2) (w 0x13ee29c846d17a9 0xca431b840b0c69 0x3302194c0310c56 0x13342a4846d17aa)))) (q (q (q (w 0x16ec41985370a72 0x333409d8c968817 0x273c4ba86d91186 0x14cc26a82cd1982) (w 0x305c0aa841f105e 0x53209dc40b02ce 0x27ec64b80f30076 0xc2c66081d314d6)) (q (w 0x12bc2a589f51186 0x4ec29a84a5099a 0x59c0c7818b182e 0x18bc2058155123e) (w 0x325a09dc69d122a 0x24941b2837d02a6 0x260a166c4d50bf6 0xdc166840b95f6))) (q (q (w 0x107c41784991926 0xb360e988e3104e 0xb3427a8a210615 0x3302166cccd0a8a) (w 0x305c2ae82cd1952 0x247c0b3818f0316 0x2a1434e89150776 0x4ee20f882f0276)) (q (w 0x11b44d689db1981 0x14e426684cf0a92 0x18ac194813b0a6e 0x46c0a5413b8062) (w 0x15e464b827704ea 0x202c2ab837f0886 0xa4c1f88247141a 0x62c52485b1182e)))))))) (q (q (q (q (q (q (q (w 0x55448f8167031e 0x10942e089ed08ce 0xf7c48a869d0276 0x18ac41783290776) (w 0x14cc2d8413b8062 0x4ac1f884f30526 0x10e464b837f1016 0x55420c882f19b6)) (q (w 0x13244848832848f 0xb3641387cb105a 0xb2c58080b91345 0x196c2ab85af058a) (w 0x2a2c2cd82cd085a 0x33040e9803f0836 0x325a05ccc170a9a 0xbc2298559029a))) (q (q (w 0x292423680b9084e 0x55420d82471186 0x15346608c17007e 0x202c1bf8c968173) (w 0x62c0c880b8848f 0x5fc48f8167031e 0x24541dd813b0ed2 0x2e6018862b0d3a)) (q (w 0x91a0c5c37f1015 0x242608cdb07e2 0x91e20d8419105e 0xacc1768b011305) (w 0x10b4123822101ae 0x5fc545859b059a 0x1a741dd841b0832 0x14e423688270a6e)))) (q (q (q (w 0x153466081d30172 0xc431589150276 0x62e1f8818a8567 0xcb2165c3571065) (w 0x202c27a8245070a 0x916252837f14d6 0x325c02385210d5d 0x12ec06e88c3048a)) (q (w 0xb3421682470442 0x6fc0c98a8b0b36 0x1064417817f0566 0x24541dd813b0836) (w 0x14e423685370d3a 0x64e018862b0172 0x130406e80d7029d 0x11c29083931222))) (q (q (w 0x11e2cd841b0832 0x19a418b85950365 0x3dc1b686b3136a 0x3760e5862b18c6) (w 0x53e291896f0595 0x325c06e880b0f86 0x20bc545859b008e 0x106c31587cb104a)) (q (w 0xeec09d817f0326 0x209c29b869d122a 0x18ac05c853908da 0x11c54541938062) (w 0xca122c41b105e 0x129c5b58b5f024e 0x1f34260803f0872 0xfe20d8419105e))))) (q (q (q (q (w 0x202c1b2866f14e9 0x311c3e186291982 0x230c2cd8c97029e 0x106c545803f0976) (w 0x209c25289150776 0x305c122853908da 0x1a7405c85370326 0xfe018862b0276)) (q (w 0x18da05cc1670289 0x2f84413403f807e 0x330427d891f092e 0x18ac2dd88331932) (w 0x2f520a2c03f0062 0x2d620680b5133e 0x125c0d88c81104d 0x208c1be814f8dea))) (q (q (w 0x14ec0d08155016a 0x22c466687690336 0x53a05acc97039a 0x333427d837d02aa) (w 0x305c64b81cd1162 0x5020a7c4190172 0x2d40a7882303f6 0xc431585bb1066)) (q (w 0xd4405c8c17069a 0x1da401f862f0c1e 0x51409d84190836 0x3cc27a8c78816b) (w 0x186459a88271052 0x230452f89ff035e 0x55435986b70cd2 0xba40cf837d0806)))) (q (q (q (w 0x7fc64980791046 0x33042a681fd037e 0x305c0a28c97016a 0x333430783510172) (w 0x4ec20d87690832 0xc431585bb1066 0x1e601f862f0bf6 0x2d620c882f1861)) (q (w 0x122448f84a716bd 0x106423685391492 0x2d46608bd50836 0x20cc09d882f00f2) (w 0xc4315803f0b76 0x2d620c8cda80f3 0x24742fe84770a85 0x18ac412882d1162))) (q (q (w 0xdf41ff86b71182 0x2e664b81cb199a 0x27cc05c8acf1981 0x202a05cc44d02fe) (w 0x19a41f889ff01ba 0x10045b086b3085a 0x68c3e588251226 0x37631588270396)) (q (w 0x1f2c41285950315 0x13d43e1880a8283 0x333426e8c630b36 0x19a44b886e10d66) (w 0x12940a081b30cd6 0x88448f80c30a6e 0xb4416f842d059e 0x209c6908c9301ba)))))) (q (q (q (q (q (w 0x2924386846d0b52 0x1a740e580b91186 0x106c0bf83bb122a 0xfc2dd88330276) (w 0x68c03c80310c56 0x1e431a8145192e 0x209c4e8835680f3 0x1e460b8b9708da)) (q (w 0x18ac01f85bb1066 0xdb45df403f8062 0xdbc4fb88fa80f3 0xdb40e587c48173) (w 0x4ee248846081bb 0x2b520a0c169032d 0x1e920a2c51f0a4a 0x11820a7c5e10bce))) (q (q (w 0x124409c86cd00aa 0x258202ac01d18aa 0xdb41af418b80fe 0x1acc36780548327) (w 0x177202ac2df0806 0x3020cfc7090e5e 0x292c57941fb8402 0x73c6904245820e)) (q (w 0x21f40e6877c848f 0x72c1a742b38f76 0xb2e66e87770f6a 0x21fa166c47d1009) (w 0x7945fb42cf93ae 0xca60488bd28617 0x3152196cbc910c9 0x1eea1a6c69f12a2)))) (q (q (q (w 0x2444ec434f8122 0xd5e227858686a3 0x13fc1c9c0fb09bd 0x1f44cf8baa87bf) (w 0x1dbc535883c8837 0x2314478444f8f5a 0x10944b4854888fb 0x132610480c08923)) (q (w 0x18d226acb9111e1 0x13f42a344fb8c12 0x14ee04886c08a3f 0x277a2a5c4af0a6d) (w 0x209421745598856 0x13400b81810f96 0x31409b8135073e 0x19c433083ff0366))) (q (q (w 0x27ec26e86e70d7a 0x17d200bc0f90396 0x1522062c605096a 0x171c54c41378a4a) (w 0x10be54184848303 0x1b8c33886d30362 0x1522292c4db0dce 0x103209ec54d027a)) (q (w 0x1d322aec2fb071a 0x2dcc3c787ad0386 0x1576100855c8ae3 0x232a2c0c0090ef1) (w 0x72c03c458783fa 0x164e5c485a080f3 0x105a187c22b061d 0x7145bf44178842))))) (q (q (q (q (w 0x98e2ad82628843 0x11a2cac1f50c41 0x149c0a240478456 0x127e308849e828b) (w 0x33fa05ac41d0169 0x144c105441d839e 0xe341c3800a8417 0x34e06981308a4f)) (q (w 0x9121b1c2dd06c5 0x17fa2cbc42b0102 0xd7419b84cb018e 0x3ec1b986ad026a) (w 0x1b9c35386610a06 0x1532063c9350e4e 0x29e426e433783de 0x5e28180168997))) (q (q (w 0x166e1e783cb0abd 0x98a2d0c9af0f51 0x1a7c4ec45c785a6 0x1ed465f8bda8ba3) (w 0x15243da45d3892e 0xf561ea8b108baf 0x17763ab808117b1 0x1dda2fec42b0699)) (q (w 0x20da2ffc1d91942 0x15da30ec76d06fa 0xa022c7c58f0c2a 0x342442546158666) (w 0x19662d087c08c43 0x2272184c3091015 0x196e40e884706de 0x19865d5847f11f9)))) (q (q (q (w 0xad610e82b51489 0x3382332c11119c9 0x9ec47e466f919a 0x1a5e63487b48d0b) (w 0x1dcc4348bff19b1 0x219234dc86310ca 0x2d7234ec7bd0122 0xc942fa46ab8c0e)) (q (w 0x10ac26d4325897e 0x1abe1b789b48d5b 0x1aee0ba81730fa1 0x1eea363ca3d10c9) (w 0x202a37cc81b020e 0x8bc65d470d91d2 0xf82115c2310456 0x26e403282a7007e))) (q (q (w 0x17044f685b10c6e 0x102c660422f88ce 0x18ac115822f12ea 0x2ac401f42318062) (w 0x16c42e084a6807f 0x14e426680651492 0x16c2153c4730a6a 0x119c2e086371576)) (q (w 0x18ac67d82308817 0xa9c205473d8062 0x25d439e8cc0854f 0x8ac11883e7054e) (w 0x8bc1f382a68463 0x23cc56f8731084a 0x102a118c22b0462 0x27b4117806507ce))))))) (q (q (q (q (q (q (w 0x19623385c10b62 0x8be30582311831 0x32ec153c5c30861 0x8c41e9440b845e) (w 0x16c423688f3198a 0x8bc65d85c30816 0x125c13988f2845f 0x9cc2a48cc084e7)) (q (w 0x11741178231198a 0x1f8a115c22b00ca 0x8a404c859f06b2 0x20fc0ed8754845f) (w 0x250a0eec1dd0f2e 0x11cc4e3423188b2 0xf4e4ba862884e7 0x3172205c3e70f4d))) (q (q (w 0x86c2fc4431839a 0x13b429b80db01b2 0x27f425c8a2108e6 0xd40f6814c8b3f) (w 0x1d8c63a87b48c17 0x13744fd844f0dce 0xb2c08f8155094a 0x16945cb85390a6a)) (q (w 0xe3c1c283e10766 0x8741dd82b506ca 0x25d429084f50452 0x17044fa84a700d6) (w 0x24bc1158601148a 0x10942668534870b 0x176429684590b4a 0x14842538975070a)))) (q (q (q (w 0x1704300892f13ea 0x8ba1c2c22b148a 0x25241a480990462 0x87449785bb070a) (w 0x26611582b5148a 0x136c5d78bfb0df1 0x8ae26d898509ba 0x8be30381330be9)) (q (w 0x8bc39b855f0bf1 0x1f02117c5c30ac6 0x13b2118c76306fa 0x1aa1c2ca21187e) (w 0xe3e27a84fd186e 0x5021f0cc011601 0x18ac3d5414181d2 0x10ac08385ce889f))) (q (q (w 0x5441a5814c88b3 0x13362ee8c488697 0x20ea296c60113e9 0x13622b1c7930782) (w 0x294c18744d98ca2 0x14b44a4430f8b76 0x1ef40e2879c8bb3 0x1f0428187628bbb)) (q (w 0x1cde50c89ce8df3 0x239c24580631149 0x32fc441448b9192 0x76c0ef87830ebe) (w 0x245f7473d83ae 0x1dd60808c648ea7 0x16a3bcc6d91651 0xd244a4405b8b86))))) (q (q (q (q (w 0x8744a1852d0ac2 0x15862aa87448693 0x12c6258850f09d9 0x1d843bb81df0edd) (w 0x1e260eb87968ec3 0x2bea3cac20b0a91 0x1cc4212479795b2 0x46c3e8473195be)) (q (w 0xac418147a58222 0x5cc4de47c39602 0x1f1641d80a5097e 0x13f442583ef0131) (w 0x1ab427a8549107e 0x2f9424286d10dc2 0xa4015857b108a 0x117c25284bf0fa2))) (q (q (w 0x20f403e85390a6e 0x2c2429b457b8f8a 0x294003857b1396 0x314a052c09b0012) (w 0x15ee25c8a8f0d76 0x1f42031c0630a71 0x294031c063021e 0x15345ef40a58af6)) (q (w 0x1aec0db809b0e9a 0x27c2052c7c5014a 0x12e4547410f8056 0x15ee1f58098836f) (w 0x91427e880d1096 0x117c29a84a50d5a 0x1d3404e842d18ae 0x19b437086d30932)))) (q (q (q (w 0x1eb403e81b10cd6 0x20ec422883d014a 0xac5f181b70d92 0x1ab204ec10f0052) (w 0x1b3402b84610e6a 0x208c59e815f091e 0x2104122880d07d6 0x55453287cf1072)) (q (w 0x1eb400a807d013a 0x20ec422883d014a 0xac5f181b70d92 0x287a02bc10f0052) (w 0x1eb403e8525094a 0x20fc51581b7107a 0x43c41d86c900ae 0xac5f181b7014a))) (q (q (w 0x10bc0da40578052 0x1b9c37186710da6 0x2bb45f8409d89be 0x20341f5883f0132) (w 0x20f427a809d020e 0x18da087c6c91076 0x14dc1c1818f045e 0x1ab408384a5101a)) (q (w 0x2760df84fd013a 0x27442587ff0691 0x9b441f8845107a 0x43c0a686c91076) (w 0x6fc3d687a7013e 0x2f8c0db8a290596 0x9c01480210056 0x8602b80a500fa)))))) (q (q (q (q (q (w 0x2fc422f8ab30a69 0x8437186d3090a 0x27c364883b107e 0x6dc02b8a290f4e) (w 0xa401580a517c6 0x5ac3e8402180fa 0x9e010853700be 0x9c25f8ab10fa1)) (q (w 0x8403140278042 0x1fac22f8b5a8053 0x7045238b9e80af 0x1b2402b81bf04da) (w 0x1eb4421807d1076 0x238c3e8856709ae 0x55402f87d1097e 0x29401080270052))) (q (q (w 0x252c2e18bdc804f 0x2c41a382c90492 0x26f450185f91572 0x26843e884bf0ac2) (w 0x135c01388450aaa 0x314a013c0a50042 0x15544d087d10ac2 0xa6013883d0042)) (q (w 0x1f4406c88e3088d 0x20f425c802100be 0x20f46298029004e 0xad41a44021804e) (w 0xa613b8048804f 0x1265a88c210849 0x15e04d81130379 0x17e16e807f0d81)))) (q (q (q (w 0x23c2031c4fd09b5 0x2761be85031416 0x85a052c2ab14b9 0x2c65f0846d16b6) (w 0x2c4648821b1709 0x2c82058c8ed17c2 0x1454601410f88e2 0x92613681c1045f)) (q (w 0xaae213807d0489 0xad62bb82751761 0x9de22d82770b45 0x5960b280950379) (w 0xb265be84e716dd 0x220a0b2c1e902c9 0x7a640a8777188a 0xc21a3c3731a01))) (q (q (w 0xdcc49c434987da 0xbaa217c0f70be2 0x2f846584447892e 0xeec60d447188da) (w 0x12b444d45258bf6 0x7941be8509088e 0x111e05388490f02 0x219a256c0f70d3d)) (q (w 0xfac018457788e2 0x2fb239ac81f0bf3 0x162e11e88970b16 0x34043e2c0450f7d) (w 0x1efc33484ac8fb3 0xb4420180450d66 0x79440387d90b16 0x227c053884906da))))) (q (q (q (q (w 0x207c04c8abd0aee 0x1e04223889f0bf2 0x1e7c0aa85f0808b 0x5dc61d85390f7e) (w 0x19a424b886708da 0x11444d8a630d66 0x227c04c85f9103e 0x1e040f28807088e)) (q (w 0x1cd2022c0a71092 0x1e43e2417786da 0x201c053884905ba 0x2c42f687350eba) (w 0x1f12223c781100e 0x19a42fc881f095a 0x29c42484030d66 0x11c22bbc8070f02))) (q (q (w 0x2dc2bb8867122e 0x273a223c435088e 0x109c0aa8a7313da 0x1a7c02a81b110ea) (w 0x215c3f480910d42 0x23c43598669111e 0x2dc40384471136 0x21243c080451102)) (q (w 0x5dc17587c5014e 0x11605388490f02 0x11444781450a91 0x1561758d1d008b) (w 0x18da053c1f501e9 0xd0c4d382a50796 0x223c58082b10b76 0x2de02a889b0aae)))) (q (q (q (w 0x3d621584fd09bd 0x26ec01883cb0c19 0xac42dd82f90db6 0x15444d80b71602) (w 0x2b4c36d40318c22 0x26458082b105f2 0x15444d8031113e 0x2f8445c890a8063)) (q (w 0x226c329899f08da 0x68c02288810942 0x1f0a018c0310eba 0x184c2c440458302) (w 0x1f1202ac26508a2 0x11e42dc40318062 0xc61a48030816f 0xe4a0bbc37306bd))) (q (q (w 0x13406742658a06 0x10fc055848c819f 0x1b7425442a588da 0xd261028b9e85d7) (w 0xe4e20c85c50b25 0x273c2ef84e3148d 0x28b221fc7730ef6 0x10fc241877b0a22)) (q (w 0x10fc3bd8ad4887f 0x10fe289850b0a22 0x6fc3b789991249 0xa4c2a683f107ce) (w 0xeec02d846b0756 0x15542fd85ad1296 0x2b545b185c10c6e 0x1e0c21f850b09ea))))))))) (q (q (q (q (q (q (q (q (w 0x14443bd89cf0a26 0x10f621e848a887f 0x14ba21fc43f0a91 0x111e2dd896f13ce) (w 0x1dfa235cbe30061 0x4bc0b2430b8616 0x59610e8030825f 0x2f1a10ec3b30061)) (q (w 0xece392877706a6 0x16ec29b8b0917e9 0x59c1fa803f0ed2 0x1d841f7830b178e) (w 0xecc3bb8bc707f2 0xece2d28ac68617 0x167a1fccb770061 0x20440844718092))) (q (q (w 0x204434448b8e92 0x15fc0f4448d8ebe 0x220c5cd887d10fe 0x1446071853683d3) (w 0x8dc62c82610581 0x19b4347866b0c9a 0x14be07b843e846f 0x1ea22bbc2070e81)) (q (w 0xf8c5fa458987d2 0x259c253864e8b17 0x14be29786248b5b 0x15c22dcc7530061) (w 0x15c613681c1197e 0x9dc2d1827502a5 0x3ec18589008b47 0x177e185876e8b8b)))) (q (q (q (w 0x17b63a181cb0e7d 0x17b40f081cf0ec5 0x844106896c83c3 0x28dc4184211841e) (w 0x252c01845ed9066 0x183624b86968bf3 0xc225cc4b90061 0x17cc01846078c0e)) (q (w 0x17d62fa80308be7 0x183a2aac5550061 0x17bc018460f8bb6 0x17a62f480308bdf) (w 0xc2195c5db0655 0x181401846018c02 0x12d625a80308c0b 0xc2260c5db0981))) (q (q (w 0x12f401844bf897e 0x155e2ed8556897b 0xc2308c9ef0061 0x294c0184613948a) (w 0x193e2ed8a8a8c4b 0xc2329caab0061 0x2be401846db91aa 0x1cd62ed8aca8e4b)) (q (w 0x2a7a39fc5db15a9 0x176c56c47418bb6 0x1d765a480308ea7 0xc21d7c3af0061) (w 0x2de401847218e42 0x1dee5ce80308ec3 0xc23c0cc370061 0x2ab4018479f97f2))))) (q (q (q (q (w 0x1f0e53e80308f7f 0xc23e2cb6f0061 0x2b0c01847d998a6 0xd661ac80308fd3) (w 0xc23f1c7e30061 0x280c018429b8536 0x201651680308ff7 0x3302403cc890061)) (q (w 0xc7401848138bb6 0x45608a8030863b 0xc23b3c5db0ecd 0x27f401847458e8a) (w 0x1ffe3ff8030903f 0xc2414c8a10061 0xcfc018482f93c6 0x20d65408030867f))) (q (q (w 0x223241ecbe70061 0x176c02348438bb6 0x3160628030808f 0xc2032c5db00c9) (w 0x167c01845d98bb2 0xc3e18780308b3f 0xc21eac3d50061 0x176c38646ab8d56)) (q (w 0x14b629680308e1b 0xc201fc5db007d 0x9cc018438f871e 0xc96192803084e7) (w 0xc22b0c5610061 0x8401840498092 0xb2616480308043 0xc20a2c5db0289)))) (q (q (q (w 0x27ac0184027804e 0x12c625880309093 0x1e5a172c5db05c9 0x6dc01845db8bb6) (w 0x93e1278030836f 0xc2238c4710061 0x180c01847979626 0x180e37e874c8063)) (q (w 0x6d242bc8f51065 0x814297485b9276 0xd5e1ab85cc90c3 0x6b61ed81ad0701) (w 0x16ca2e6c3e31019 0x170464d45b39032 0x110c24b8b4a90cf 0x2af42ed87c9103a))) (q (q (w 0x21ae2d988db1032 0x75c3a48a011019 0x14344e7486d83aa 0x21ae40c886b102a) (w 0x13d466c83931039 0x16cc41083ed085a 0x10fc436886b1036 0x1e2c40c89cf0a2a)) (q (w 0x2bec40e43938b9a 0x2064466876b19b2 0x1736406882109ea 0x207424b86b51021) (w 0x173420c841f0ea6 0x20541f1880d03be 0x21ac40d85570726 0x20641f6842d0b66)))))) (q (q (q (q (q (w 0x2bec59b43938f16 0xe4e1c9870c8b67 0x204440c8afb165d 0xe4c39a85cd8e62) (w 0x32fc3a446b59032 0x1c340a2830490d7 0xe4c35a88151032 0x5540d787a8860b)) (q (w 0x132c2528537132a 0x20344cc81d712e2 0x208400d870d07c6 0x1d043b386d90ed6) (w 0x20543c584f51032 0x75e18283930d6a 0x20540eb873512e9 0x75e1c988190d6a))) (q (q (w 0x7ce0f981ef1331 0x2d32182c7b70819 0x144c4ba803f0ece 0xee21c9c1d71032) (w 0x16a453784c101c6 0x5c461d820b183e 0xe4c01f874107a2 0x27b42e6439383ae)) (q (w 0x75c40c803f02e2 0x20520ebc393102a 0x77c0ed85cd90d6 0x71c0e185cc83b7) (w 0x76e0ed880d0b12 0x6f405d806d1635 0x50c03881fa8b13 0xe1c0d6838111f2)))) (q (q (q (w 0x342c40683db060a 0xe520a1ccbf037e 0x182c0a5863504de 0x2c940c681911636) (w 0x2fc05d858900da 0x9d4399418d87d2 0x246467285f704de 0x2c6c59287c911fe)) (q (w 0x28404a809b1022 0x25665f8815031a 0x2c9447f89190bed 0x50c04a80350082) (w 0x76c3c54095837e 0x2e8440a4095812a 0x1dac1f4880d03ca 0x7345a940a1812a))) (q (q (w 0x2543b580a10f52 0x7445a94095837e 0x2543a481bf0f52 0x79c5a940a187d2) (w 0x1d240df80a1101a 0x5c3d44095812a 0x11b44718b97094a 0x2084566880d1332)) (q (w 0x132a050c01b0ed6 0x26642a681eb023e 0x307c56684a5101a 0x25400d8c330142) (w 0x118c61d40a19042 0x636105859e8287 0x28440c81430e1a 0x25445687a88143))))) (q (q (q (q (w 0x2d643f841438036 0x1220c8c0830102 0x10ac252881b148e 0x206400d81431422) (w 0x50e3d4839309ea 0x273c0d6c467103d 0x1dac1c988190286 0x1d244e888111042)) (q (w 0x1d240c880a11386 0x50e05088111386 0x2820c8c3930a91 0x50c2a440a19932) (w 0x2640a1c54d03f2 0x148c28e883483b7 0x50e0c881430a92 0xde41ba82990789))) (q (q (w 0x47c2b283630a0e 0x2841f687f1145e 0x5fc04a87c7102e 0x76c1cb89d10f52) (w 0x7fc40689c30e92 0x2ccc2a681f90ed6 0x270c3a48143103a 0x212c39e87a08143)) (q (w 0x1e340ef882a8287 0x2a94551417f9046 0x1f7c0e880128323 0x76e08d87de8027) (w 0x20fa0f5c1e50f11 0x7ae2ef81eb16ce 0x204a0ffc1d90f69 0x1e3213ac3e3038e)))) (q (q (q (w 0x9d61f182750c56 0x21f442281df0f35 0xc163a287d883bf 0x11b42d943638ec2) (w 0x6b44e78815103e 0x29620d6c7811032 0x21242fa845309a6 0x1f2406c80df09e6)) (q (w 0x207c29b8067035a 0x2c9a033c4b91032 0x64421241ad997e 0x155435f85bb0c4a) (w 0x203424087f08323 0x1d24168830105e6 0x125c40e84991602 0x6221bac80b012a))) (q (q (w 0xb442dd86371846 0x1d24245880d0842 0x120c2a68cbf040a 0x1e2c03381a3023e) (w 0x20720c4c80b0142 0xdd440a8189035a 0x62603381a3023e 0x52a102c7130fa1)) (q (w 0xdbc1ff403b8076 0x5cc0ba87cc86eb 0xde614e828282eb 0x15fc33b8693033d) (w 0xe4e1f3858a8703 0x186a1cac3310fbd 0x211a1e2c4dd126e 0x7dc0cc442183a6))))))) (q (q (q (q (q (q (w 0x4e00986ea8333 0x7de10b821b0b69 0x109c27384e10035 0x114e37284a501e6) (w 0x1f64231c3e3007d 0x5bc1f280070262 0x122e0b781968263 0x1092283c11b0445)) (q (w 0x24bc4664425925e 0x148e49788f68a3b 0x25ea2b2c92f139d 0x24bc4ba4589925e) (w 0x16ce49786d88b17 0x3a008c92f0021 0x24bc005400f925e 0x129e49784a68017))) (q (q (w 0x1b6a2e6c92f15f5 0x24bc39f46b5925e 0x148649785208db3 0x49236dc92f0ef5) (w 0x24bc4024125925e 0x1cce49788288e27 0x11721c5c92f0715 0x24bc617445d925e)) (q (w 0x149e49785268e7b 0x176239fc92f0ef1 0x24bc1e945d9925e 0x1cde497873687a7) (w 0x512024c92f0091 0x24bc3984145925e 0x176e49785da8e63 0x11c2248c92f0921)))) (q (q (q (w 0x24bc1a44471925e 0x19be497866e8693 0x5da0c8c92f0321 0x41c675417781f6) (w 0x2a241f04745838a 0x41c65543e191ba 0xfbc3d74761909e 0x1b543bccc550ecf)) (q (w 0x1e261fa87ae8ef7 0x318c3f9839914a1 0xe641ff47b786da 0x326442881d31466) (w 0x1dc43a28a510f22 0x14721ccc8390f6e 0x66a3a2c43d15c2 0xfb441247b782d6))) (q (q (w 0x20940ad89268f93 0x1fc604081c307da 0x1fc43a782f31601 0xf9c41c47f18f22) (w 0xdbc21a84028fe7 0xb1401f85f8900b 0x1fc41f685bb1602 0xdbc39d8858858b)) (q (w 0x19c4353839906ca 0x41c0b086e70d7a 0x58641c843d109e 0xfc2aa8a1d0091) (w 0xb14426839702c2 0x1d1442743998f92 0xdfc27a8771142a 0x20940ad81610782))))) (q (q (q (q (w 0xe643c881c507da 0xb14426840f1072 0x15541a1416187ce 0xb16315839702c2) (w 0xe662aa86bf08e1 0x269c2c78a890249 0x210c2af44718b76 0x6042dd84711372)) (q (w 0x2f8435843998732 0x2094673846f02f2 0x1b4c62a884d058a 0x213c0838cab0dc6) (w 0x103c0b087f70732 0x2afc21241618822 0xe660b08766858b 0xfd41cc855500d1))) (q (q (w 0x18ac2dd81610f5e 0x1a41f7882480d3 0x238a034c1610f5e 0x320412241618972) (w 0x21421ccc413081e 0x28c3a781d10a9a 0x1ebc1cc81bf133e 0x1d3a051c84f07ea)) (q (w 0x15a4040857d1672 0x1b8c36988e1090a 0x104420781071956 0x1a4429884f082a) (w 0x28e051884d0f12 0x186c1ccc09910b1 0xd1438084f50e4e 0x12e40b089090ad2)))) (q (q (q (w 0x103c05183ed1002 0x18ac0348853082a 0x10d415e40a38f92 0x213215ec8250742) (w 0x103c03e899f0ef2 0x41c3b343458822 0x1cc42ab8849109e 0x9ec23684650b6a)) (q (w 0xd1424282c3109a 0x3cc38386d50822 0x1a9c1ad82bd06be 0x10542b787090d26) (w 0x28c3fb823d081e 0xb0a051c06910a6 0x15bc38486931902 0x214c20a840f047a))) (q (q (w 0xfb43fb42bd80d2 0x1dec38342bd857a 0xfb43fb823d0ade 0x104420782bd109a) (w 0xaf60348853082a 0x1c1c36a84110ef1 0x10543fb823d0ade 0xd160348853081e)) (q (w 0x20e41b7845d10b1 0x9ec426846507c6 0xfb40518345057a 0xd161b78398857b) (w 0xe6615e80a30fe6 0x12140418b030e9d 0x164a22ec411081e 0x11b42438465954a)))))) (q (q (q (q (q (w 0x20e42dd845d109a 0x1c1c36a83450132 0xe643fb823d0ade 0x105420780a3057a) (w 0x265a034c06910a6 0x1dc2051c415081e 0x72c3a78851197e 0x21320e7c1cf03a6)) (q (w 0x1cc421e42bd887a 0x28c42688530a1a 0x103c36988e118aa 0x24d43b086b90822) (w 0xb7c0e784030d66 0x1d9c1a2c06910aa 0x1d821ccc85906de 0x10442078c55057a))) (q (q (w 0x28c42989350d9e 0x143425342bd8e02 0xaf649a82bd0ec2 0x21444f884971099) (w 0x24442128455026e 0x267c426443d8a1a 0x41c122834d00fa 0x1dc427d843d109e)) (q (w 0x100453183650776 0x104420781cf068a 0x1a442a82df0826 0x1ebc3fb82bd0d66) (w 0x20e41cc83ef1072 0x2e8442842bd8fee 0xf8c15e43458e9e 0x1ebc0418344857b)))) (q (q (q (w 0xd1662a8485092e 0x214c05187070daa 0x104420783630aaa 0x1a442a87f706aa) (w 0xaf4412862b057a 0x10f631588248733 0x2ca44284455857a 0x13d427e87af0ee2)) (q (w 0x103c26d876104ca 0xd1222ec84f0826 0x216422e86e30da6 0x104420783990132) (w 0xaf403488550fee 0xe662aa8314868b 0x1fdc22a80a310a6 0x23841a2884d057a))) (q (q (w 0x58442640a38dc6 0x1dc215ec455068a 0x213c65580fb066e 0x18a15ec0a3057a) (w 0x1d3a031c413081e 0x1a442a84a106a6 0xaf44288345109a 0x28c0b08760857b)) (q (w 0x213415e87af08aa 0xaf61f680a3868a 0x1d3c28984a110a1 0x109446c8b4310b2) (w 0x13cc2fa84330bf6 0x105420780d901be 0x1a442a88530146 0x26f425e859f09ea))))) (q (q (q (q (w 0x37e2cf8adf097a 0x28c408782a50d61 0x167c39880df0972 0x255422e40df8146) (w 0x103c04c8859146e 0x43e0348855082a 0x262152c3f50145 0x238451b885907da)) (q (w 0xa943d787610dc6 0x28c20a840f01be 0x37e034885510a6 0x37c152c2bd0879) (w 0x291c2b2859e81bf 0x43c25c849710a2 0x215442988250c56 0xfb406f884d00d2))) (q (q (w 0x152442840df8146 0x12fc4de410f892e 0x213451f86b10ac2 0x3945068049021e) (w 0x28c03488550aaa 0x203a034c0df054a 0x1092051c06907e2 0x1ac41288abf0c0a)) (q (w 0xc743fd8a4719a6 0x37e034880f0aaa 0x1094087c46715cd 0x1ac41288abf07d6) (w 0x1a44078555063a 0x155406f84b51326 0xa961f5882481bf 0x1a440783f101bd)))) (q (q (q (w 0x31541f987ae81bf 0x1c1c36a80b1109a 0x1054208840f146e 0x1fdc034880f10a6) (w 0xaf42bd8858857b 0x1a440780df0146 0x1a42bd880e857b 0x5544f68490868b)) (q (w 0x20e4240892705a2 0x244034880f07ca 0x21342dd8625039e 0x1fdc1f288390892) (w 0x1ebc1f588250146 0x203c15e885507e6 0x135c56b80df00d2 0x213a06fc2bd10aa))) (q (q (w 0x215206fc0df031a 0x119c2e641cf857a 0x73e40f81cf0b3e 0xaf603483f3101d) (w 0x32445f088ed0d61 0x28c3fb8c55109a 0x103c03186e30da6 0x1ebc0e7884f0822)) (q (w 0x18e06f8851057a 0x18e031834510b1 0x1a4407862b0549 0x162c2a4406380c6) (w 0x28e24b881280d3 0xbaa06fc0490a91 0x134c31c41cf8c92 0xaf645f81b0854b)))))))) (q (q (q (q (q (q (w 0x190c33f86831919 0xb0414c837706f6 0xb7c67c88f118c2 0xbae5b0882d0f96) (w 0xd164c689e50801 0x1acc17588330b76 0x6c433686690d1e 0x2645828ccb16c2)) (q (w 0xf941aa862b0346 0x159c1f8842d0162 0x193453f861685d7 0xdb449643539182) (w 0x22a4631440f8396 0x1622208c1cb095a 0x14da209ca21016a 0x178432e44158976))) (q (q (w 0x3dc0e686ef0a8e 0x7c4051443386e6 0x24240418cc30e96 0x95c1fa8b8f085a) (w 0x27b44cf81bd084a 0x1f41f7862b0a96 0x176c54e8556887b 0x153a224c0990686)) (q (w 0x112466180a30416 0x10b412b80830e96 0x10f40ba83f512ee 0x20e315807d07de) (w 0x5d629c8b5b02f9 0x11b418a89c90aad 0x1f4315842d16c2 0xcc16380bc87eb)))) (q (q (q (w 0x1f3415b84390072 0x12bc25d85890c9e 0x19401f80990c56 0x243c2f88c94817b) (w 0x14dc27a851d02aa 0x2043a580bd09da 0x1c340ba846d04ae 0x19458282490612)) (q (w 0x1e341fa83e707e2 0x2643d58ccb007e 0x2f6041807d0c56 0x27341d681870849) (w 0x1a6a0c3c4ed0a6e 0x1d042d285750652 0x129c27186970596 0x2f34233820b0a3a))) (q (q (w 0x244375420b88da 0x82c27884390fae 0x61c2c48b8f1212 0xf8c1f6842d11b6) (w 0x11b423380bd0106 0x2bdc1f18208830f 0x9261a78c4a8417 0x148c104c20915ed)) (q (w 0x16d41db8538856f 0xada163c0bd030e 0x129c25785310072 0x2a7427985230aca) (w 0x143416385570886 0x25f45d58c3b07c6 0x61c1f6842d0106 0x26c40fb807d017a))))) (q (q (q (q (w 0x7da041c0bd030e 0xd443eb40bd9362 0x2f423688db0dd6 0x142421940bd87de) (w 0x12ec06c8536830f 0x20c05e862b0f9a 0x7de099832a817b 0x2eac3ca81710415)) (q (w 0xbc4ce83ed085a 0x49c011811b00fa 0x82e43380bd0106 0x2eac08d80230411) (w 0x267409383ed085a 0x8e03e8083005e 0x8a104c3b70415 0xf8c05e820913da))) (q (q (w 0x14dc272854907a2 0xee2011c0830412 0x8c31b85a903ee 0x20c09580090a72) (w 0x10ba011c0bd0412 0x18c61c8649062e 0x18c2a0818683ef 0x61c3ca882a830f)) (q (w 0x21c212844d03ee 0x95c3c6854b13da 0x2c7c38687ab192a 0x332c3e5882d007e) (w 0x46c4ce80230132 0x540958127005e 0x1f43158083017a 0x95c3ca80a28047)))) (q (q (q (w 0x155c2dd89c91986 0xfd414780e50b62 0x2abc011847300fa 0x8e0118abd0046) (w 0x211a017c99f17e1 0x12cc577408387c6 0x316402686148147 0x1a9c5198af306c2)) (q (w 0x1eb205ec0630ce2 0x7843b7874d0392 0x20f44c485f2830f 0xd7c18682350aaa) (w 0x72632688c106ba 0x15544248a0d0091 0x7de25c84f283c3 0x22431e42098886))) (q (q (w 0x1ef2047c063011e 0xfac40e420b87de 0x1dfc0e5820a851f 0xb1e30387fa856f) (w 0x834109898b0fc1 0xac45448c488653 0x44428d8946869f 0x215c5de829e86a3)) (q (w 0x26444e827306fa 0xfac42387bd0396 0xf94094812301e6 0x330a08ec11d0efe) (w 0x47608e812387d6 0x10943ae85a50c49 0x21244e6853508ce 0x48c08e83eb18fa)))))) (q (q (q (q (q (w 0x48e221846a823b 0x48a094c0f7081d 0x98a091c209005a 0x1bea0e5c2d3067a) (w 0x330a104c17902f6 0x554175433d82f2 0x1fac22f817486bb 0x21cc43286c70d3a)) (q (w 0x554006811d0162 0x211c2ee87bd02f2 0x10b40b5817307ca 0x267c2dc43ad87e2) (w 0x2340e743f581b2 0x238c43286c7010e 0x41c519866b0dc2 0x30c03e83f510e6))) (q (q (w 0x1ef407081550fca 0xcf41d6881d02e6 0x1564432408780c6 0x238c2dc40c391c6) (w 0x36404380c310e6 0x22540b987bd01c2 0x21e19e83ad103a 0x70c43f8cbf0eb5)) (q (w 0x1e743de8b69038e 0x5ac0b980870187 0x21e0bc8cc30ac2 0x38625f80d98a6e) (w 0x21c28841c39986 0x109c5be86c6839f 0x117c43285a5069a 0x2429c8c910c62)))) (q (q (q (w 0x2074083842d010e 0x21cc1f783eb0f7a 0xcf61f689b70976 0xcf41f78a710185) (w 0x1ef40e98082867b 0x70e1f681c28107 0x3400480af133d 0x27c2057c3ef0386)) (q (w 0x70e252899f0556 0x21fc2c385b30de5 0x70c04180c3056e 0xf8c42383ef0f7a) (w 0x12ec43980d7010e 0x330c05783eb103a 0x20e04389bd01c2 0xfbc0df819b0185))) (q (q (w 0x2ae42d58538815f 0x2bc255823519ea 0x21cc08389b701ae 0x9ec00483eb103a) (w 0xfbc3de80910772 0x21c0e783ed085a 0x21c20a808310ca 0x1dfc208828e810f)) (q (w 0x10b439a8425008e 0x222c1f787bd07da 0xf3c1e5860f108e 0x2194070833d078e) (w 0x12ec04383bb0106 0x38466180d9096e 0x21e09081e08107 0x2bca057c23d02ed))))) (q (q (q (q (w 0x13b2061c3751152 0x18c00240d78222 0x3660318646800b 0x150a070c0630c91) (w 0x18c3ed412180c6 0x73e031863c8387 0x2cf2147c0630c81 0x18c19d42ab80c6)) (q (w 0xcee0318c5a856f 0x1c8a00fc063003d 0x18c2f5433d80c6 0x8ee031823a869b) (w 0x1b02140c0630501 0x18c00e43ad80c6 0xf1e03184a2803b 0x14ea078c06301e1))) (q (q (w 0x18c02a43ed80c6 0x17e031805e80ab 0x151a031c2090fb1 0x197c3768135030a) (w 0xdfc2f8866b0cd2 0x4d60e9836d01ee 0x1dfc0c2ca470a39 0x5540b8879d026a)) (q (w 0x21fc1f188470fb2 0xfac40e878109ea 0x634031820b0972 0x4d60d185fe80c7) (w 0x7fa098c00d0261 0x156c02a4135826a 0x7fe27f843080ab 0xd82104c1a30cc1)))) (q (w 0x3244643420b862e 0x2d6c476821b11da 0xdfe01a8ab4862f 0x24920dcc2dd0371) (w 0xdbc2f142dd8bf6 0x1eac350876c87eb 0x40f904e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1787947744971800582),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,67705675727151245697269793),(11,460550267830307604527801688089),(13,14362787926),(14,1022662088029581465168818470943),(15,14942074387581001416719),(16,105562713768000),(17,14429347855),(19,16711876722),(20,128102769434758),(23,1080969473215438912),(24,1121515066619011186),(29,55616823422429918951276679),(31,12483534963),(34,132504037474448),(35,9187428918740993122419),(36,127008157302898),(42,4132543599405718667321),(43,5903674260600472608903),(44,9150666050926625734753),(45,1851565),(46,111611974123661),(47,1072086299564918101250582765585),(48,6309507128873035325576),(49,1080982120619196528),(50,13758840947),(51,118209714733110),(52,16711950540),(53,14362820694),(58,7564029863616033464461),(60,2398324453952106733582),(65,16107331696),(67,1040449722094084210),(71,14351922699557398528015),(74,12214255649),(75,1237139),(76,2039994),(78,299615645498780756036223762457),(80,123707273224246),(81,64987621918987124745617555),(82,4543789635498434097596882393235481),(83,65590719675157392651329676),(84,127007485845639),(86,13892968607),(87,93696215596118192817561625),(88,207),(90,118210990121095),(91,4021840596621674741794),(92,36572404367797585294180384),(94,71946777681972486200700469567958466566),(97,299607786041985620508739362830),(98,14295646322),(99,849263441162063704976221536281),(103,34457485285851971472023567),(104,123708548259985),(105,7896026205551422775430),(106,1080969475833340078),(107,972895731106128019),(108,1823976541990764550),(109,98416425255046),(110,2398324455051618361358),(111,127008694173810),(112,1841990940500246534),(114,15168037003),(115,65289410557456870878118033),(120,1837530777085706319),(122,103367622153040725921095702),(133,7627097208897392872371151748735037),(135,1017926228211253386),(138,118211795632242),(142,131955825238128),(143,963870386419859479),(144,3689767695691845009436),(145,127008022519922),(146,98967590625448),(148,23878683261842329021177881),(151,64684246680384153739993227),(152,869281600038428811),(153,1482931),(154,1008893188419813409),(155,15101141145),(156,279798327561762288056119066655),(157,1486250004741447690),(158,15100747927),(160,56826413324833400894414988),(161,1116998271174115361),(162,123709622001779),(167,4464630027627306311705),(176,14430101618),(177,10671595659),(178,16711647346),(186,909829389914701962),(187,11437526309087280939033),(191,8265006138415385100321),(192,1974445),(194,119311441739929),(195,864778000075456545),(196,56221765740376878754291735),(197,14508844000472858901004305),(198,15101255794),(200,16175128690),(201,11437274089914821189654),(204,7121150362266048299148),(206,1035927981531652239),(207,130568453148416927244681254),(214,8301854572421703131190),(219,118207097659506),(220,11142189240628413808657),(224,864778000343957537),(225,1747451636638908488),(228,127247965455200005283831830),(229,19442231328228242143259605249863049250),(231,1751918947952836614),(235,119309226369078),(236,711654513232846881),(237,67707778687504694805348448),(238,1008911880117420065),(239,8486511185786510819361),(240,127008022642802),(241,1008911879848984609),(244,5030631862445970836595770831593519),(245,1008911880117485601),(249,9150598470542459920441),(251,118210788769906),(253,7121235930108675588232),(255,31133418915283602346598425),(258,58034195383254618657792033),(260,4868288394206338693908301862920218),(261,11437499269896189689875),(264,247723820377620494),(266,91819019944070),(267,94018043199622),(268,15235375292),(269,124804368777350),(270,136904365752434),(271,14905419600110310195234),(272,92918531571846),(273,95117554827398),(274,99515601338502),(277,846820507706706249576388157522),(279,123709487783969),(280,9150296712868308394014),(281,23757471843),(283,86743637538542289527496718),(284,11437526317883373985814),(285,30225322453892447301099559),(287,9150404801458388541468),(288,10846928735012546469894),(289,10847144912192706764806),(290,26297162157928485549760526),(291,34155069282443883503075345),(292,569514684466311547505743290383),(295,8523359645634908962930),(297,124258706997407),(298,1035927981531660455),(299,113262180851790),(300,14508844018487257410486286),(301,34154552728566677006180377),(305,277330306866150144393750085666),(306,12618117929805699014681),(307,16174669995),(310,1008911880251736097),(312,945858186933665938),(313,118208037216370),(314,8265010625519586385951),(315,136355549880457),(319,132506990272657),(320,34456525915544701768908806),(321,1342104577746755594),(322,127004197142558),(324,1080967826968477808),(325,9150422813659485626426),(326,1121515068297052238),(327,1769933346462318598),(329,837765199746654346),(333,1103512216337170546),(335,19647258430245742634549270),(337,1080977172481572918),(338,129756936446140),(339,1417387),(340,9150404799260976144438),(341,15089702383366206349318),(342,8892195438572791562396),(343,918831641232777354),(344,1974441),(345,8486511167094544711713),(346,9150666051479267647654),(347,930967483754975380807849967688),(350,19647110820264355939172366),(354,1040455772965273766),(355,127007687352434),(356,38386042735230309766337391595998986354),(357,1008911880251703329),(358,111611974221965),(359,8855446079355061403737),(366,74051170959814380025741344),(370,950359589014364275),(373,69822329095762210667618330),(376,16174817455),(386,124259243548786),(387,1072087206259336866963938205728),(388,9150449853955188408377),(389,1008889883777048600),(391,132504842739826),(394,124258706997422),(395,13893189766),(396,11289920813158069854226),(397,11289920815357093109778),(398,124257096065138),(400,1117015867252736089),(401,8486367051903113371681),(402,134152969150578),(403,837769598330101906),(404,1612415116274950179),(405,819754100241612915),(406,8855365002462174257199),(407,3813551096499689358700880822673548),(408,58034269170230913495998497),(411,15100797081),(413,411077715827796721407849408258558233034758),(414,247605841542286926641138581510),(415,9187559539073642471538),(416,932325396946477086),(417,132506319274158),(418,1441284387747930144),(419,299605367821352953635194265625),(420,123708749914265),(421,7969808679346279465096),(422,14351832620417824284678),(423,132504976982094),(424,136903627317395),(425,127243907144476693860114454),(427,61146921975065661993044060364001869858),(428,127005875413106),(430,69822329095784206470217759),(433,1017931725769457778),(442,11806461178467179749408),(444,1342132616232787978),(447,61964938354003734032400519),(448,20106906193156853304402915175497547814),(449,65288746528717261354746001),(450,65289927304984464110731294),(452,72846488039983529633185824),(453,1121498023584948377),(455,6862796847897752903769),(457,129757540262060),(458,67706930159792552986853409),(460,1040445325859733618),(468,11142342363015744405542),(470,8782530966035846037480816169443342),(471,124259109658738),(473,124808194433181),(482,36573843362474465589395478),(483,30226687643573136355033104),(489,1121523865665241272),(490,12953493618),(495,12618009843414642122777),(496,788216805872902174),(502,8782530970267713599941270992846879),(506,7626953570371634206016490975977494),(508,124259243802738),(516,16174817441),(517,1008902534402801697),(519,5801279234161443785724697627803695),(521,972895730703474823),(522,14429667475),(523,136355616759977),(525,86871082655759),(526,34155069282441684479819793),(528,8855301908088200896543),(529,9150512907648506642489),(530,14228750536),(534,1425454),(538,1974321),(543,123709487775768),(544,160950038534037874867708354574),(546,1008919576833032222),(547,1117025213303406744),(549,1654867),(551,102265185525790),(553,1932160251974828183),(555,1292558934397468686),(556,257522661221303457866307723295),(560,181424519471114),(561,12953297011),(562,1117025214578606279),(564,13758849163),(565,127006881923186),(574,299616552525263421529146122272),(575,1080969473349263407),(576,23878683279857277890461727),(581,6936696433976766726283),(582,9150512881256066441231),(586,34155069282443334821085215),(590,132500950171782),(591,1035928528602734689),(595,136903762043084),(596,103375628089502813068115986),(597,14206428078128464511811598),(600,968391028141899890),(602,14295916658),(604,14430134386),(606,118211661160562),(608,963886882650996851),(609,132506319274143),(612,4543735173391625697805835942592648),(613,299608089085196348100224221206),(614,62266321312731443424788495),(618,279794095989347741577211330592),(620,1062178850905948235338357096462),(629,972895731307823254),(637,16711852220),(642,26296202859679909463449626),(643,7932879158553416450186),(646,1679547),(651,1040450275608289415),(654,119311441690777),(655,12987052816778924843040),(656,136903761952921),(657,968386083359498375),(658,16174194749),(659,869296444452053127),(661,279794096099992167325771186190),(662,136903694557298),(663,1013393482733314071),(671,1085491767695327406),(677,14430150810),(679,123709554942097),(681,15838961803),(682,15504007282),(683,15436898419),(684,31133049944360135990435854),(686,869298093518168209),(687,124806650757288),(688,127003996086386),(689,7600923335263932358715),(690,123709622509772),(694,31435871654537908059422734),(696,105563720744993),(697,108202698242195238399959087),(699,8301904116418535981072),(704,1035946125621125267),(705,8892199937224012447774),(706,108202661326189092844003375),(709,136904298930380),(713,1117025214578606280),(714,65288488220254285113467015),(715,255041945254986797511415685137),(716,15237406969485557424159),(717,124807254859944),(718,1117024664621465800),(720,7084369466306188484638),(721,614090803631881119930512515220),(726,75264487744112172197150889),(729,123709622419609),(732,8486470661086043594866),(734,16174915754),(735,16174891181),(738,554655172754491303161277718551),(739,2271889873847502041422045460684834),(742,16175014092),(743,31435871654542306642878486),(744,10552379826725038841878),(745,711652861348012062),(747,118757859786782),(748,1121515066552057970),(749,136355616858227),(751,1008911879848075288),(756,134705409843314),(758,886437612163849164542370693178),(759,124808731189362),(761,134155586650226),(763,819754099772031030),(764,129757875617906),(766,255041945144283810672975011862),(768,16712114290),(769,9150449851753615007760),(771,16443154546),(773,65287861012938631364616327),(774,67707446668608470952304655),(776,14295449714),(777,16712040562),(782,9150422813657874776121),(783,1008905284121591904),(784,9150593972440189042721),(785,75264635318065312367788238),(786,15839436914),(790,27381350458),(799,1008893738108371040),(801,14315123789751604543522),(802,2312442300355490579888528234397714),(805,12618117929806504124441),(806,3449143),(807,136355281272947),(808,3514655),(809,124259244089458),(811,14499591230488700059682),(812,9150449851754554531870),(813,9150666030035837517881),(817,26296534923593984359268377),(818,64986551913254707258335368),(819,7600878300365559554063),(820,3383583),(823,64987289796530653948436616),(824,3547423),(825,14794739135668052885538),(826,26576044090),(827,11142297321521979711530),(828,26844479546),(829,1116992773347090489),(830,13892837515),(831,3186983),(833,3186987),(834,51683349887643250088689678),(835,3252579),(836,19647258394225192691089440),(837,1116998270905163831),(839,3481903),(841,3547439),(842,3186995),(843,8265069173412978876431),(845,41210936217151951820151936521968410656),(846,8855364983772758269967),(847,10551893420373096783894),(851,3547447),(852,136903694655641),(853,12147990642),(854,12618036865563303231567),(855,36572404390318332344270870),(858,136903762042994),(861,864778550032515136),(862,3547457),(863,16175087821),(865,3285347),(866,16712081639),(867,8855473096552094556231),(868,8486466157489234174016),(873,3481935),(876,136353670561907),(877,112163609067634),(879,9150593972441799458873),(880,3449175),(882,3514711),(884,132505581273289),(885,711649014735487006),(887,36574286124867380446691360),(888,3514721),(890,86744892178370621763682336),(891,1035908187906162790),(892,9150296712869919252510),(893,1080944184179867760),(894,9150404794861318774800),(896,3383655),(897,3449191),(898,1400676665629884454),(902,102266796138550),(903,1117024657037074511),(904,596758430023459518457370312736),(905,8486515702033878155378),(906,132506654679185),(907,10588822942266880737311),(908,1998909),(909,15167996043),(911,747778050492341194612722188326),(912,10537295986),(914,111063224967282),(916,1896081971361808440),(917,299616552525258930575983132742),(920,14564319436),(921,8523368657785053610098),(922,14362976371),(923,1085495068646383831),(924,11806208973589243494429),(926,98967590600871),(927,123708749635737),(928,136355281313907),(931,16174653597),(936,8265069192107898028065),(937,136355616759923),(939,810742502202146832),(946,65289853522512868277403784),(948,1417373),(954,11437373171306787553299),(960,118761685311602),(963,240186664156269352916145717279),(970,1843415),(971,129754990026866),(972,810742502202245148),(975,136905036890226),(978,7932964726946336424000),(979,1008911880251637793),(987,846764701413179539),(988,1679548),(991,124256962101362),(993,1121511768487010418),(994,8338874179505261527154),(998,837749804301860922),(1000,864771402066083904),(1001,126458200187085),(1003,927821796849270862),(1004,14429667442),(1007,1008886590141939808),(1009,136904701296754),(1011,8596943934656338837640),(1012,124257364779122),(1013,23879015370781403396653070),(1015,1040432130444902538),(1018,534854176828936409132123234440),(1020,10551893420373029634070),(1021,134155922456690),(1022,126458401571023),(1023,136900808777842),(1024,1974377),(1025,48362825760364177378099336),(1026,11807001641209125330976),(1027,118208171434098),(1028,34154552733070276633559054),(1033,123157785501792),(1039,14430060658),(1047,1042382087290659613793833115686),(1054,127558852329586),(1060,118761685434482),(1069,16624574865262352122691598),(1072,8301904116411758010391),(1075,1679530),(1085,1035926881885814886),(1091,26297162157915291007500302),(1093,1080962878159519856),(1097,1116991675178483832),(1105,14362001441),(1107,1117024664017289336),(1111,13624639659),(1112,9150422813660022513722),(1113,1121523865061171353),(1114,9150621011627119288416),(1115,1117025214175707324),(1117,13892968593),(1118,2941215),(1120,3449209),(1127,3383599),(1128,13872496542763753201752),(1129,36573843362457421347078166),(1131,36573843430029008950460454),(1134,1080950781651984414),(1135,594245071879327059109264850984),(1136,3481959),(1137,1720527),(1138,1085462078800461854),(1139,127008023109834),(1141,1654811),(1142,1695883),(1143,118211392708743),(1144,11806425149669892284448),(1149,11437526296992653131814),(1150,14508844018487257410519054),(1151,779210707002671249),(1153,4381461043096104420541146531512456),(1154,1085497817962438868),(1155,2629947),(1156,1974504),(1158,15101075609),(1159,10588976082247068614688),(1161,19647258394216945615552526),(1164,815239504021635225),(1165,6752269527285920596103),(1167,86322065752122),(1168,702645114417717281),(1169,3383607),(1173,2810167),(1174,195611453197918226425913270294),(1176,2810143),(1177,26599578080260235488083990),(1178,3383639),(1179,3088727),(1182,2810191),(1190,19647258394225192422604814),(1191,7600743172038122463310),(1193,16174915760),(1195,8560329705972183711912),(1196,8486340029205837258813),(1198,13208413754460270542886),(1199,19647110820264355939139598),(1200,14508844000472858901004302),(1201,1085494518957547689),(1202,8486340030308973068315),(1205,3481969),(1206,16624574905800796888285198),(1208,10588976081697312604185),(1209,127007485706375),(1212,1116998273120780461),(1215,7969898772231695442056),(1216,6862891440529069260833),(1217,1080966171660509242),(1218,8486430102296889712670),(1219,113643491624268673533354039),(1223,19647258394225192691040270),(1224,1116976274834137143),(1227,13208332681418425950255),(1228,1116998272919207993),(1229,15167873163),(1230,13893157006),(1231,1695886),(1234,13872496541113814548536),(1235,16175087786),(1236,4706088536082561923127191480107142),(1238,1999089),(1242,19647258430258388293386262),(1244,1933493),(1246,14094557338),(1247,1080959577744744497),(1248,1080943079768596527),(1249,15100780689),(1253,1080969473349509184),(1254,118211594494102),(1256,15100797085),(1260,1531950),(1261,1080977172749623354),(1262,963870386016215063),(1264,151046518514938761147261861910),(1270,1679514),(1272,1695942),(1274,136905573990569),(1276,1080982122229792827),(1277,26599578134303431016529942),(1279,10551929440923711389721),(1283,16926990841650492131688462),(1284,132506654875817),(1285,1445722007819452472),(1286,1851597),(1287,16926990841650492131721238),(1289,53199119357155448965939336),(1293,55616491349509745386070151),(1296,118761685926023),(1298,8265069192108703334433),(1299,299615645461891771489036132384),(1300,1843233),(1301,1843289),(1305,10551929453568162258970),(1306,72846488039968136470396960),(1308,6826056503580221866120),(1309,5608458783280471924752),(1315,1720525),(1322,74962256293718157952106630),(1323,136905372827879),(1325,1008893188151312417),(1328,123709487841433),(1329,96718234826095207838384153),(1330,1261651),(1331,679963),(1335,14295728282),(1340,12655011418502538395680),(1348,1974453),(1350,118211593429015),(1353,14094147731),(1354,931039717331005828323848421448),(1357,70427898814747242860322966),(1363,132506721984657),(1367,1302667),(1368,1286283),(1370,7564079388915934544008),(1371,118761685434439),(1372,8523413693231168536710),(1374,1532043),(1375,127008761258150),(1376,7600716159789227188321),(1378,132504104345705),(1380,1532077),(1382,15101075613),(1384,1261643),(1385,16711639221),(1387,16175079625),(1389,13097638680886774136866),(1390,41210449345230768672792641907717226632),(1394,1080990364070625359),(1395,1017924578943811722),(1400,123616834470152191827386402),(1401,10551929453568162258958),(1402,837768498281513018),(1406,1117015867454570701),(1407,851282596369686674),(1408,1974448),(1410,105565599457344),(1411,1121523315305160857),(1414,6862891410292029530143),(1422,116009685147786),(1423,837756402579759239),(1425,927841586380546102),(1428,123709554942105),(1429,534854175943384603354314457224),(1430,1080987069697146934),(1431,1080963972637253686),(1432,7600761173241753772063),(1434,931005871798895159290219675704),(1435,1080977172481187894),(1439,117269494144196338226946082),(1440,124807523311784),(1443,1008893188419747873),(1450,132506990272683),(1455,118761685377159),(1456,7600896314764337471503),(1457,1999053),(1458,8855274904080005603375),(1462,571996609764109550677863374870),(1464,8486470663288824971398),(1466,131956429406352),(1470,8523413684433464967302),(1472,1080950781651836958),(1473,8486322008206566809616),(1474,15168299178),(1475,111611772813446),(1477,11031603344631304355874),(1481,8523413693231168536719),(1482,9150666052579047956630),(1484,123155973406774),(1485,8486511180284925698087),(1488,15100797073),(1489,837748703112060986),(1490,927847083938684992),(1491,1080987069697228864),(1492,1008925627905581208),(1493,927828394320977935),(1494,1008911877231206464),(1495,12617969311018801094687),(1496,9150666051479267508390),(1497,1008893185533534238),(1498,1080987069696950302),(1500,1080990361252012111),(1501,7600896314770914394139),(1502,8855274911783164182555),(1504,26296202859679909463449614),(1505,1080977170870575134),(1506,827016490278240978391219650574),(1509,911186135677808726171221499951),(1510,7600923336362504347663),(1512,7121168378859754864656),(1515,927828392240463889),(1516,810742502202261534),(1517,711647913545687070),(1518,864790096045736000),(1520,1695879),(1524,1008919578712080442),(1525,7563957798873827778696),(1528,1080977173152276544),(1529,65289927304997658451706002),(1530,1062973769357050028),(1536,8892141388779454971934),(1539,13577348635934797389872),(1540,111225640025577860217970735),(1541,8892141388778314014750),(1543,123709555220625),(1546,1121528809910419486),(1549,16376537276),(1554,6715326496793754263686),(1557,1117005965339533329),(1565,13557522589),(1568,13208413754460270772262),(1569,13892698183),(1570,4464580488031405129753),(1572,927840490828922958),(1573,8486430115490425069607),(1574,9150620988537844391975),(1575,1008908578696323130),(1578,12322780866295170981919),(1579,100949106358957323512569887),(1580,11437373169657520111647),(1583,1085491767493902508),(1584,11806425149670160719904),(1589,23878056036510077672480790),(1590,102264246001680),(1591,279794095952431733781381193750),(1595,1581102),(1601,1035941171577012321),(1602,1040455771018895529),(1610,102264782872600),(1612,15100780697),(1615,9150548933144977547322),(1619,132506654941360),(1622,9150593984536695742522),(1623,132506654736553),(1625,217903743965704379781087436817),(1627,1974460),(1630,126456320385126),(1631,15100747921),(1633,131953878524016),(1635,1693477163070554168),(1636,9150666047630171045977),(1637,136351925076083),(1639,1117024664016584783),(1641,1720459),(1642,1117015860944183375),(1643,118761685704851),(1647,16926990787607296603275286),(1649,4178651795082777512440015679045646),(1651,1695898),(1652,11806425149670160793647),(1654,1040450275608043655),(1655,8892168412026620747834),(1656,1080987068354125882),(1657,1080987069697179706),(1658,8855473083357954695207),(1659,72544035498842526474166311),(1664,195611453197918226425913270297),(1665,8782716688776668839248514517295126),(1667,8855446047466539458593),(1670,255039526444008785631066185753),(1672,1499182),(1673,100610615795727),(1675,31131869222130632009891854),(1677,10551893412126692392977),(1679,1302574),(1682,11806740428032691372064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc49a8a6509b9 0x21a41b987728823 0x73e0e78642885f 0x1f12218c46d062d) (w 0x10843de44338aaa 0x1dfc36382648843 0xdcc07b8a0e84cb 0x112654485f6887b)) (q (w 0x76a205c2ed0815 0xd41a541db8222 0x3bc21244558236 0x11be58687aa88bb) (w 0xd8a231c46303b1 0x18dc1f1881f0b4a 0x7641ed83e508c6 0xe5c01f41d987d2))) (q (q (w 0x11c621f877688c7 0xf6c40f821906c5 0x8661f2839708c6 0x76410c83e31055) (w 0x15544ab41d99386 0x76451481348433 0x153452d413587d2 0x4d60df83e9026a)) (q (w 0x8820ecc1bf14c2 0x29a231c11b0262 0x52c0c78151032a 0x1041c6866508c6) (w 0x6fc09a82fb0aba 0x6840a38b5e814f 0xd8a0a3c0710446 0x52e1f2855f007e)))) (q (q (q (w 0xf6c2068387014e 0x284a0cac135037e 0x51e1118035028e 0x1c40a3816f065d) (w 0xf6c2068135032a 0x3a43db4147837e 0x6fc09a83db028e 0x46c50d414787c6)) (q (w 0xcbe07687b6832b 0xcbc112806d0915 0x52c1c380ed032a 0x29c0df813507c6) (w 0x29e1ed814705ea 0x1e645ec81c70c3d 0x2cac3b284ec828f 0x14740a48bea8297))) (q (q (w 0x9d425e84ed0293 0x6fc17a840d0222 0x1bc0604195826a 0x28842768223027e) (w 0x4d413a81490972 0x6540df82f5081a 0x764053855d028e 0x444138406f826a)) (q (w 0x52431584b91092 0xf8c23782f5081a 0x4d42ae8147037e 0x76403787b5014e) (w 0x1ba060c40500df 0x146c296413f87b2 0x4540758afe8293 0x26a2075c7f502a6))))) (q (q (q (q (w 0xd044738111172a 0x7ec47780bf059a 0x10417d83e51786 0x3ac28e8953022b) (w 0x1ed402083e50292 0x2f6417d83e307ce 0x1bc05381d9037e 0x65609a80c1027e)) (q (w 0x2f641f381150f69 0x4fc05381d9037e 0x155a08ac1350182 0x1fd20fdcc5f1412) (w 0x45428d89f50c12 0xf8c1f3819503f6 0x30409f8bd90082 0x9d40538135037e))) (q (q (w 0x2fa060c1d9014e 0x4562ce8279033a 0x4542e085550725 0x3ac0a485190a3a) (w 0xf9c1f281470082 0x6fc09a80a70182 0x1bc0ec8407080a 0x4561f1806f07b2)) (q (w 0xe344a9851d01d5 0xf8c09f81470082 0x1bc06081150602 0x29c09a83e5037e) (w 0x146c354406f83b2 0x1bc13a83d48183 0xf52053c1d9014e 0xf8c03780a7089e)))) (q (q (q (w 0x2d1c01f83d480df 0x29e0ec806f07c6 0x46c293803b0015 0x44409880128077) (w 0x7640378b47026a 0x5bc0b5801281d7 0x17429c4115968e 0xf5c01d81150332)) (q (w 0x1bc5a38135037e 0x109202ec0a703b2 0x53401e802509d6 0x46c01d80770a3a) (w 0x1740cd81a1022a 0x1bc5a38135037e 0x187a01dc0a703b2 0xbdc2c1875703a2))) (q (q (w 0x3c009403d85fa 0x10dc21240138016 0x10341c6801280bb 0x2d1c0df83db0302) (w 0xec07480a7007a 0x7640378b47026a 0xe442318a9a807b 0xa203bc51b1166)) (q (w 0x960a884f1004a 0x4c01281310a0d 0x146c1c888b300ee 0xec07480a7037e) (w 0x7640378b47026a 0x4d408d80ea8027 0x7841f18812804b 0x7da014c1d9004a)))))) (q (q (q (q (q (w 0x8f4315856d084e 0x1d54012807f05c2 0xa445a887d1056 0xf9404a83e30f6a) (w 0x76401e887f00de 0x2122009cc770026 0xee3dc80298a3a 0x1bc009803d11b9)) (q (w 0x18ac012803a807b 0xf40e883e30e96 0x1bc5a383db0026 0x4e1f4813503b2) (w 0x1d02012c51b16bd 0x148c3ec853908f6 0xac01281bb16be 0x1d640f3887c804b))) (q (q (w 0x59c0ee402b908a 0x49c01281bd0026 0x1454594403b837e 0x182c401814a807b) (w 0xec01a81bd0012 0x6fc0938025007a 0x2ad4032881e8013 0xd41f780090a3a)) (q (w 0x6fc012803d0076 0x26c51481e28013 0x7aa012c0130012 0x940de854d02ce) (w 0x240938013037e 0x1e9c1bf851c8013 0x6fc40f8a290596 0x6dc3c080090026)))) (q (q (q (w 0x28a41368171007e 0x14744f680130012 0x4c0048a290596 0x2c21c897e804b) (w 0xee0398071084a 0x3bc01d8b5f0175 0x9422a814d02a2 0x9b43d3811b006a)) (q (w 0x4c0df8a290596 0xc8c43e40098012 0x7044e18186804b 0x9b425d8a928077) (w 0x5cc20a403d8026 0x29845d0892080df 0x2e843a64077837e 0x1e3c530843f03aa))) (q (q (w 0x27440df801300ee 0x59c102863e80ef 0x3ae4e68424814f 0x3be3c681c50f55) (w 0xb2a08ac42110fd 0x20fa098c0130076 0x4d62bf8bcb1812 0x10b209fc1110b71)) (q (w 0x1dc098414785e6 0x59c01f87d88293 0x4c098814903d6 0x1f6440380a68263) (w 0x1be004801300de 0x1bc01f862b02fd 0x4c2037c0770026 0x3bc5824077845e))))) (q (q (q (q (w 0xe52053c03f0c56 0x15c403b803d04e6 0x24009806f014e 0x9b40b887d8807b) (w 0x65a037c03d0026 0xee203bc0ed0792 0x3be1f580ed8656 0x5041ca816d050e)) (q (w 0x6fc1168071079a 0x9b4165803d0012 0x1c603780130f4e 0x6fc01e807701dd) (w 0x5b4006806f07a2 0xf400982cb04da 0x1dc007804100c2 0xb2c01e81bf02da))) (q (q (w 0x1c400987a704da 0x10451c8664801b 0xe540b480770022 0xf400481bf001a) (w 0x4c3d3826d0596 0xc7c051400d80e2 0x39c02084250022 0x19bc0b4811101d2)) (q (w 0x1b403983950a3a 0x9b43d38071001a 0x2400981bf0596 0xec1178009807a) (w 0xf41f780090026 0x362e086128013 0x1600286cb08c1 0x6cc1cf8183019d)))) (q (q (q (w 0x1cbc262867113fe 0x17ec30c80a50dde 0xdf400b84a50ff6 0xfd426e400f81f2) (w 0x46460864d0dc2 0xb0a009c1471601 0x306a01ec20f041a 0x108a020c60707ba)) (q (w 0x6244084061892e 0xba4301406d820e 0x1482037c40107fe 0x1c5c579400d801a) (w 0x8cc07086fe80e3 0x1d2c3348d1a80e7 0x78403540778d66 0x2042051c0f3020e))) (q (q (w 0x29641d8869100a 0x33e3a386ab0abd 0xdd2073c74717b9 0x7240d786b7073e) (w 0x11742d140ef8dea 0x1242aa883d157e 0x9ec2e185f88223 0x8d412583a90e7a)) (q (w 0x133c29b413186b2 0x51e3158be88283 0x2a246778caf15e9 0x18ac0a381498302) (w 0x6440a3c62b19e6 0x53641589830297 0x5a654a84c70a3d 0x19ac1ba839f1465))))))) (q (q (q (q (q (q (w 0x194c399416b8d6e 0x54558821482db 0x2ef41a681f50222 0x1f942aa8a0d0346) (w 0x1bb40b488de82df 0x19a4249848f1182 0x1c2c0b781b10cd6 0xddc3bf8b3f0cae)) (q (w 0x13f4048856706fa 0x2834024816d00d6 0xb6444487e50aaa 0x2ac43f7416985a6) (w 0x5545de86db157e 0x5be2aa8a0d063a 0x186c1ff83bd04c5 0x19a424988c10d66))) (q (q (w 0x5a40b781b10cd6 0x12043f289bf05a6 0x5b403584fd092a 0x159c0d18a0d0092) (w 0x10b40488555063a 0x5340a3870f07e2 0x129426541698296 0x13f4041865b0866)) (q (w 0x125c2aa836300d6 0xd8c035806d0e1e 0x51c2aa814b02d2 0xfc424a842c82d3) (w 0x1aa0b7c87f02db 0xd8c05181c902d6 0x52c0b788150dbe 0x15540a681691106)))) (q (q (q (w 0x266c3ec414b828e 0x78409183f901b6 0x9443eb40db8aaa 0x8240fa8ab10222) (w 0xc741cf839d0ac6 0x155450683f1085a 0x32142ca817c829b 0x2ec45ba80070db6)) (q (w 0x233c098824f157e 0x68c0a68d250d66 0xfc4216831d10ca 0x64406d8a0d0092) (w 0x51c0a58555104e 0x4c400787728263 0x21a406d806b09fa 0x3e0a3814b10ba))) (q (q (w 0x28c03584fd01dd 0x3c408842306c6 0x21a442e819110ca 0x51c2aa814b104e) (w 0x16ec327400f8162 0x4c60078b0481df 0x3c41f8bf10322 0x4c40108488828f)) (q (w 0x3e007814708da 0x16f42a985bf0525 0x142c2b28539120a 0x4c61f885490e6e) (w 0x335c28b862b0f99 0x4c423384730aca 0x51e1ae85388263 0x2e1c10d82151761))))) (q (q (q (q (w 0x11cc2b28cd70a2e 0x3c098814708ce 0x26b40aa81408263 0x1522077c2eb01de) (w 0x1b9c325876d0b66 0x10b425282df07da 0xbac0aa83f10a6e 0x20b43e588271066)) (q (w 0x1ac0778ccb0e6a 0x3be315800f0262 0x15944828b550b79 0x5f2098c5490e6e) (w 0x334c04b8c251932 0x12bc29b8a2109da 0x25e1fb81310a16 0x41c402814900ed))) (q (q (w 0x332c03588271016 0x3c0d180ef012e 0x25e2ed854880ef 0x3a03bc62b00ed) (w 0x299c21e41318f2a 0xa2c3b684cb029e 0x10743a58107197e 0x20cc4058309020e)) (q (w 0x4c4035862b104e 0x3c07780771996 0x155450680de80ef 0x1de03b800f01bf) (w 0x184425a85610865 0x4c60e486b681df 0x37c58280b100ed 0x68c053400f801e)))) (q (q (q (w 0x28340884077801e 0x2b720a0c55504a2 0x240c58e824d0f7e 0x155450680490222) (w 0x644088c1410866 0x2ac439087df006a 0x1e9c13682cb037e 0x1dc00781d30346)) (q (w 0x6420a0c00f1452 0xcc401a811100ee 0x15c40df8ab10e42 0x20fc0d187a70596) (w 0x28a403b8141001e 0x147c415400f801e 0x40c0d94077906e 0x4463ec806a8207))) (q (q (w 0x50610683a90fc9 0xb7c4df8cbf0efd 0x18744874147885a 0x269a0a5c40f0516) (w 0x3c2ab834304ce 0x1d2a0b4c9db029b 0x5a418a84a11176 0x3c0a685571066)) (q (w 0x2da0a6c8130c56 0xdec1fd8c070542 0x1cc42a440b786ee 0x2a2415688b682d3) (w 0x16a4681416b95ae 0x39438681750a5e 0x11f4397842d07e2 0x18ac2ab861d166a)))))) (q (q (q (q (q (w 0x330c2bf81a3007e 0x18d42fd8637197a 0x5be65f8ba281cb 0x5a441383bb01ca) (w 0x396661862b00ca 0x1adc4608a2b0c35 0x18720b9c57f07fe 0x330c072817302de)) (q (w 0x1940b4882702d6 0x332c315803f197a 0x2f72072c14d001e 0x394582414d85de) (w 0x5be20b830e81cb 0xeec31b810b0c69 0x5d640280668217 0x127a0bec2b1019d))) (q (q (w 0x5543ec412b8256 0x1ab449e8c548307 0x14dc29c84a508be 0x209c215815509fa) (w 0x20c40c1806b0162 0x1b5a0c3c3f1085a 0x117c3a58c5500be 0x153429c814b0406)) (q (w 0xfc421681871056 0x1f2c41681550346 0x1ac05888270856 0x20c407288370306) (w 0x1044402405f801e 0x15220a5c10709fa 0x52c41589ed0b9a 0x52e405806b106e)))) (q (q (q (w 0x41c27e8a650789 0x3442cb874a830f 0x5c36d88270eda 0x129429c89ed08da) (w 0x15fc0c3882b0a6e 0x202c184814b1066 0x20c40c1806b00be 0x554072800f106e)) (q (w 0x263c0d58410802f 0x14fa02fc1550802 0x16ec4d686370bd2 0x5541f8853701a3) (w 0x21a40b6889c8297 0xdec12041878162 0x23841ff8c570ade 0x1b8c11986bd0da6))) (q (q (w 0x1ab437f86810dce 0x225436382ab01b2 0x5740af84970fca 0x65650583fe8313) (w 0x87c21682e300bd 0x6541bb837b07e2 0x217c3ea857f01b2 0x117c0c4886510c6)) (q (w 0x1ac29b8539094a 0x127c3ec838f002a 0xd540ae815f02aa 0x5b60b6889480bf) (w 0x17f443f80f9028d 0xfc421684950902 0x1dca0b6c45f02da 0x1534216809d03f2))))) (q (q (q (q (w 0x1e4c42e83f10afe 0x1ac0b6886510c6 0x17c29b84b90a72 0xe7c0ad8155030e) (w 0x3c0a580b1074a 0x44202fc01701ca 0x1e2c4da8111820e 0x1334489414b847e)) (q (w 0x1b416882ef05e6 0x1ac2368b0101a2 0x1aac29c87d90e8e 0x33520b6c1a30a6e) (w 0x91c3af8187997e 0x198c08388690f06 0x62644e882108da 0x1b9c35e8375166d))) (q (q (w 0x65623684fd0456 0x1b435780a11029 0x1ac0c4819508da 0x5b429c87d9094a) (w 0xe7c02f814b0a6e 0x55400b815b0746 0x5e072800f0346 0x17e35980b70801)) (q (w 0x52e478882f0d6d 0x1d620b6c6e90b25 0x62643e877d197e 0xa7a0cac5bb08c9) (w 0x2d84688419793c2 0x5b62dd816c8333 0x38607084f901e1 0x119c2d282a501d5)))) (q (q (q (w 0x21241ba85350776 0x3c625c806706c6 0x9c20b6c4b902d9 0x1d2c24b882b1386) (w 0x5b441981a30936 0x2c441384b90b02 0x16c41688684833b 0x1fac22f85bb1602)) (q (w 0x10ac1f8842d0122 0x2c4413819d00d6 0x1b0c33c41a19062 0x19ac38185ed0466) (w 0x10ac0d081990362 0x20c4413819d00d6 0x66605881a3106e 0x676220839d0801))) (q (q (w 0x6c433486b3086a 0xd3a0d0c3f1085a 0x2445d58b0105f2 0x2c41f8842d0342) (w 0x39400b81990346 0x291c07541a1801e 0x21a434d812b0962 0x10b424a852b0d2e)) (q (w 0x12e408e818d07e2 0x344208ec0b10346 0x6ae44e812b8a56 0x192c26d81471991) (w 0x2f1422f8535094a 0x10b424a819d0d8e 0x1ac05881ab07e2 0x1b4c33586e1023a)))))))) (q (q (q (q (q (q (q (w 0x6c433486b30cda 0x51c0958864828f 0x25ac02f412b8162 0xe9a02fc66d0cd2) (w 0xefc13e8c61120e 0x7c34c821f0632 0xdec02f81af01fe 0x1641c78a2706ee)) (q (w 0x2743b98cbf0d2e 0xfc421682df1756 0x218c42f87d50afe 0x4ac689886910ca) (w 0x2c41aa811d00d6 0x3c0d081990346 0x1ab200fc0e5002e 0x16624f838f0896))) (q (q (w 0x3940b6855900d5 0x7c410800f1132 0x123413f842c80bf 0x120c2dd805f0122) (w 0x2054050816a80bf 0x2014036881b01ea 0x1ac33586e10906 0x39433486b302ea)) (q (w 0x5b4035409d801e 0x394007806d01ff 0x17c04e81af0906 0x27c202fc01f002e) (w 0x27600780a5032a 0x5b4035899f00d9 0x6bc0d8807d014b 0x17c04e86b30cd2)))) (q (q (q (w 0x7c00b80e5001e 0x3cc0cb8cf080bf 0x634667409d81e2 0x634359809c81e3) (w 0x109204ec06706de 0x14d423385a50c4a 0x19a40d780f3139a 0x12e41b180f1013a)) (q (w 0x1a2c0c386fc813b 0x227441081970936 0x5c02f801f106e 0x47607a8bb881e3) (w 0x20ac40a86df032d 0x42c65f806e8257 0x1be40d881d0ed6 0x20cc316833515e1))) (q (q (w 0x65c2828403105a 0x25c4037836f06ea 0xca4078811d0256 0x1b84381896b0d66) (w 0x19ac33686691182 0x274035806d035e 0x7c00b800f0906 0x221a037c05f01ca)) (q (w 0x14ac21680ab1886 0x238c252846d062e 0x138403e8c42813b 0x1b8447184a5013a) (w 0x1ac0838a330cd6 0x2274410886902c2 0x6143b9409d906e 0x65c07980f71092))))) (q (q (q (q (w 0x19c0b0836f104e 0x1b40cb40ab8972 0x39440888270846 0x42e3e9816881e3) (w 0x2ac03580b101e1 0x7c00b806f013a 0x1ce200bc05f01ca 0x117c02c401f8d7a)) (q (w 0x19b437086d3090a 0x14c00240598cd6 0x224a002c48508ea 0x532029c0410562) (w 0x2c0429b80d10e8e 0x5540ad878f0082 0x1b2402c405f9046 0x2440b681b100d6))) (q (q (w 0x211442583f1085a 0x5c41d805f001e 0x3d407f405981ca 0x2940d7866b0dc2) (w 0x2114425805f00b2 0x20fc0728021001e 0x20fc5f880171076 0x844cf4059802e)) (q (w 0x5c072805900bf 0x2a24073816a80b3 0x39400b800f02de 0x140c659406f80b2) (w 0x7e40fe876f0e9a 0x2760ad854d0f1e 0x1dbc07c85031265 0x27424d874d197e)))) (q (q (q (w 0x208c0c6806b0d92 0x2734389409d9076 0x39404e40a58972 0x211c02c800f1096) (w 0x39402f801700de 0x1b842544017802e 0xaac00286dd0da2 0x10ac0d281a702ba)) (q (w 0x2e6a002c0091146 0x544048856d0232 0xb44176826f085a 0x13d425285370b2a) (w 0xd40df84df09c2 0x9421587a70596 0x16600488a30346 0x1f4216840b017d))) (q (q (w 0x1b9c33881b50ff2 0xb2c01a81bf00b2 0x234202cc1a30f4e 0x18d426c85fb0e5a) (w 0x14dc29a818f08be 0x1be00488a3094a 0x25ac31885b70269 0x1ab439586e30bf6)) (q (w 0xe0c21684f500de 0x6a4036891b07e2 0x1e9c16581bf01e6 0x15c43908ab1072a) (w 0x24451842b0346 0x9442e800500b2 0x5441587dd0c42 0x22d43908ab1072a)))))) (q (q (q (q (q (w 0x1da430f82b110fe 0x68c05385710d56 0x2c4007801703a6 0x2f72002c0171452) (w 0x563a386ab0562 0x68c2b880a717e2 0x16600b8005107e 0x68c02c80a700bd)) (q (w 0x5c5148005002e 0x5e3048424800b 0x166349803d0759 0x17e1b582e70805) (w 0x1dca037c08d0205 0x13d4013408d8a42 0x29e0838b2c813b 0x188a055c0990009))) (q (q (w 0x34625c86010d6a 0x1592072c5910849 0x1d2a073c54900ca 0x2f04040854d040e) (w 0x24343b6814f06e6 0x1ac3158837104e 0x39e1f2870d01ce 0x3c61f2855506c5)) (q (w 0x39e04c80e701bd 0x2b4462a40f99026 0x12bc02e40ff884e 0x147402ec4ed09e2) (w 0x12640a48c6c8207 0x95c07c862b13b6 0xd82051c0a301f3 0x43a08cc2c30742)))) (q (q (q (w 0x2afc55c8425000e 0x3bc1b18119046a 0x43e21683e50aaa 0x276c2628ac5056d) (w 0x126426e84770e96 0x3c40358cad00ee 0x43c41b882b0926 0x1934370868f0dda)) (q (w 0x19ac33686691182 0xf9c216869f0122 0x1de05180f901ce 0xf543eb824d0e79) (w 0x3c63b487211562 0x80402182c70fe9 0x2dd42528365085e 0x3c45dd89fb19be))) (q (q (w 0x109427e8abf046a 0xd8c506806b0092 0x21742aa80ef0322 0x3e4051807710d2) (w 0x26407381a307ca 0x20540c88b2e8087 0x10c07c881101ce 0xe62021c0b107ca)) (q (w 0x253c434407787ce 0x12340408a3a8147 0x16344b1821881cf 0x12657e804881f3) (w 0x11ba04fc09f123d 0x18ac0d1882b007e 0x4663158cf2821f 0x10c514810f0085))))) (q (q (q (q (w 0x25b203bc077021f 0x41c0d383a3074a 0x115a095c0091146 0x4d642d81b50742) (w 0x24434b80f11661 0x2afc11a812b026a 0x68c0778a0d084a 0x244518095020e)) (q (w 0x155421680770086 0x1de1f383e5021e 0x1092078c55501f1 0x3e62aa80ef0d7e) (w 0xe644138077189d 0x51e03b8833021e 0x51c1808ca701f1 0x7443a5810f07ca))) (q (q (w 0xf9c03b80431056 0x10c08780de8087 0xb6c16b833c8087 0x84c03940778cee) (w 0x3e60aa811080e7 0x226443186e10239 0x43e5798d170cd6 0x1cc1b0857f0e09)) (q (w 0x1a744318c4b10d2 0x68c08780910116 0x43c23688ea821f 0x55404c87d900d6) (w 0x5741d280f90746 0x1a5a087c62b02be 0x345c0a3c07d133e 0xe9407c810f10fa)))) (q (q (q (w 0x3e631581a30746 0x2dc2087c3b3103d 0x12e40878b1f02c2 0x68c1f2811106c6) (w 0x41c03580f30086 0x125c625410f8c56 0x217c03b411199ea 0x21434e83a110c6)) (q (w 0x4d41b080910116 0x19340d1811100ef 0x6bc336868f0cd6 0x312a088c62b02c2) (w 0x68c03b8c4d023a 0x1a3c33586e10c9a 0x1ac05881af0cda 0x1de04c842d0222))) (q (q (w 0x22c042831300e5 0x22d409a83610ad6 0x18ac43e887f1736 0x19ac326870300ee) (w 0xf9407c810f035e 0x26402183e7085a 0x20740588b2280ef 0x1de1f28077102a)) (q (w 0x2464042c55d10f5 0xacc4b283db11fe 0x10b40958d171706 0x10c0d181d107ce) (w 0x244518107037e 0x69c0aa83e5012a 0x3e61d283a300ee 0x21f41f38d170859))))))) (q (q (q (q (q (q (w 0x69c1d183a501f2 0x2445181070086 0x3e61f28077012a 0x68c5c1841b0269) (w 0x2445181070086 0x10b407c83e5012a 0x43e03b81d107ce 0xf6c1ea87690109)) (q (w 0x10c0d182b30f36 0x157400587d6810b 0x1c8455883d50ed2 0x267c3b9879307b6) (w 0x8f409a807d0122 0x71c0e6810f010a 0x25400488a3020e 0xf9c21680f907ca))) (q (q (w 0x4d2042c0770c56 0x10b40428b9b028e 0x25408380f907ce 0xf9403b80091146) (w 0x157a03bc0430346 0xbf417b8b410f2e 0x18ac2dd83431602 0xa0203bc07707ce)) (q (w 0x22c1b0835f0666 0xc52026c04d047a 0x1340d940858aae 0x13633886a7035e) (w 0x1dc41580b113b5 0x26f404f899c81f3 0x137426f84a5084e 0x15442b587070dca)))) (q (q (q (w 0xbc41a1409f862a 0x16f4014410f8aae 0x19b434782c304f6 0x10b411e8b610362) (w 0x1db4087818307ce 0x3cc08380f700d6 0x202c02188310346 0x1dc05880f907ca)) (q (w 0xa0c001831a8053 0x1934341869506c2 0xda41b8866b0c86 0x24b434f84ab052e) (w 0x10b411e8b6118d6 0x209c014810f07ce 0x1f2c41681a30162 0xf9440580431062))) (q (q (w 0x3e403b8099106e 0x2a9c2be809e8007 0xf94405842d047a 0x33419986448053) (w 0x8e41b0835f052e 0x1a9c16182c10ff2 0x3d437386930ce2 0x8f4014882716c2)) (q (w 0x41c3a5803f085a 0x74423783e7195a 0x68c00180091146 0x10c41887cb105a) (w 0x20dc41583e51016 0xe07c80770132 0x14bc4308a6100d5 0x202c014c003020e))))) (q (q (q (q (w 0x1940b4407787ca 0x15ac2a88314813f 0x10b411e804d0e12 0x202c001809f07ce) (w 0x26441b857f07ca 0x10c41980771062 0x2d9465f876c809b 0x10b411e8c6b068e)) (q (w 0x1dc026882707ce 0x20c44058099106e 0x136001804307ca 0x19c3e98349023d) (w 0xc02183e50052 0x29403540298346 0xf9401480f300da 0xa014c0030086))) (q (q (w 0x18ac021810b031a 0x632036c003009a 0x1de001804d0c56 0x15da04fcacd0005) (w 0x25942ac854d0102 0xc021815b1776 0xa040c09f0346 0x28c4d2409f921a)) (q (w 0x21944318869085e 0x15640738932814b 0x15341038ae50856 0x6bc33588c1014a) (w 0x1dc0358081013e 0x18ac01480990086 0x1de0368003009a 0x126c27a8c0f0e91)))) (q (q (q (w 0x1ac0ad842b1266 0x28440880670f16 0x1b403b881b103a 0xa4001804307ca) (w 0xa014c04d0c56 0x10e04c8029012e 0x634026c4470a91 0x2640148003121a)) (q (w 0x153400140298086 0x1952001c029037e 0x2ed2014c093051e 0xfa422740438006) (w 0x12ec06b406b8006 0x160c203879680db 0xfa400185bb1602 0x2c403583e90086))) (q (q (w 0x1ae0c687fc8087 0x42a03bccbf1701 0x113c5eb8081831a 0x1ef42a2854d17a2) (w 0xc9c2f940938006 0x2bc2bf877e812f 0x296204854c813f 0xc057c44f0509)) (q (w 0x33610d8a548007 0xc0a06bc2b904a9 0xae41fb40e78572 0x43e15c895681f3) (w 0x2df2088c2b915cd 0x3004216411d8572 0x4d615c8bf48257 0x3520a3c2b90685)))))) (q (q (q (q (q (w 0xae416440d58572 0x56e1f0842c829b 0xe62056c0ad0859 0xae4022415d8572) (w 0x21615c8084808b 0x228a078c2b901e1 0x5c313415f8012 0x29404940178b22)) (q (w 0xe1f480030086 0x143da80b11785 0x4ac58040438006 0x4c0ad40938082) (w 0xc00280430f6a 0x4e001835501f2 0x296009855704a5 0x462095c003174d))) (q (q (w 0x4c2ab84c3014a 0x46668f8012814b 0xd54184814b1045 0x8f441b857f0006) (w 0x19dc1d084d48297 0x233c16f823d0296 0x320c0a5c8f10d66 0x56e08c80b1014a)) (q (w 0x265c3ce801f0e11 0x154429b842702ce 0x27e41b1812709e6 0x20c37d883306aa) (w 0x27c4958264803f 0x1d4157409f912a 0x2ec05f816701aa 0x44c01a81ed037a)))) (q (q (q (w 0x235c5ba809b013e 0xe3c00f801b0856 0x20c1b780030df6 0x21941aa8cf5112a) (w 0xdbc009815b155e 0x46405880a50256 0x21f40a5887e803f 0x294095836f003e)) (q (w 0x23ea00fc1190162 0x209c67480358736 0x1cbc21586bd0d4e 0x15fc11e898711ae) (w 0x1bda03ac4fd06de 0x59c557872100ae 0x6fc001802b03be 0x2abc02b86fa8057))) (q (q (w 0x20c683875b02ce 0x794185802b00ea 0x4ac0df801303ce 0x2c408c801f02be) (w 0x2240704057814a 0x15b446b81010212 0x22d416f842b0b9e 0x21f443f8b9b10ba)) (q (w 0xdbc02b87dd10f2 0xd5400f815f0256 0x2c445381190162 0x23c26281c2803f) (w 0xb043ba86ad0a3e 0x1b94378848f0926 0x1c2438386930d4e 0x5b400d858509fa))))) (q (q (q (q (w 0x2c441d8b0105a2 0x2114425883f047a 0xc41187cf1082 0x51c2a880a506aa) (w 0x5b202bc01f0232 0x217203ac01f014a 0x6c388887d0b0a 0x1acc38080b100ea)) (q (w 0x16ec1aa880506de 0x7c08c81470aa2 0x1c242c2407580ae 0x5b4168801b060e) (w 0x226405888691602 0xd5402b8075106e 0x4640a38551014a 0x116c0194057803e))) (q (q (w 0x6542c980d70d76 0x2c0417f81bd1212 0x3d43a680f30042 0x161438386e50932) (w 0x212c41f80b11076 0x4c1aa8003108a 0x51c2a885bb014a 0x57c0df801f0232)) (q (w 0xbfc624403380ae 0x10651287510082 0x1c9c1fe85250c31 0x161438487010d7a) (w 0x57c0c082d10082 0xc2c0158b0106de 0x57c00181e509fa 0xff2015c1470aa2)))) (q (q (q (w 0xb4435e86a7006a 0x21742c28b010e12 0xac415887d1736 0x4c1aa836f0162) (w 0x4640a38551014a 0xcc02b815f003e 0x4c02981428027 0x29400f818100ae)) (q (w 0x2a344cb40138006 0x8f4491870106be 0x1e144e18bda803f 0xae3de81730782) (w 0x1ec4015809302d5 0x4c227818d0216 0x19643d687bb0f56 0x28a41aa8003000a))) (q (q (w 0x33c0b540338026 0x1ec4015814702de 0x4c227818d0216 0xd5432c87ad0f56) (w 0xc00287bb0066 0x347c019c0131452 0x311419b876e806b 0x8f42bf818d0036)) (q (w 0xc4228847160a 0x214035404186aa 0x20cc0398c4080a7 0xe8400c804f0196) (w 0x19dc05c82c106be 0x1c0449188cf047a 0x661b784030d66 0x67a029c0530a91))))))))) (q (q (q (q (q (q (q (q (w 0x15e2bf88f10d7a 0x99400d406b9986 0x32fc0c684f514f2 0x6416f89c10a9e) (w 0xdbc1aa823d00d6 0x6e200cc0530082 0x1d640bb86630476 0x15340f781f10efa)) (q (w 0x6c4ac88cf1246 0x23c40c689d10d66 0x221444a8cbd10c6 0xdbc02980191062) (w 0xcc1aa80350082 0x27440b540198026 0x4c0018019006b 0x1cfc4c040198066))) (q (q (w 0xce032862b007e 0x660098a290031 0x233c33b80ad1855 0x198c17486b30742) (w 0x1e0c3af83c10e72 0x7bc0f881f30f42 0x15344e8801b037e 0xd5444e8ccb031a)) (q (w 0x1f0442588370026 0x6444c8003000a 0x4c00c87c1006a 0x2f72009c003000a) (w 0xc42ec40198b5a 0x3e201ac00d0ffe 0x13dc02a40418006 0x4e04c801280a7)))) (q (q (q (w 0x4c001800f089d 0x2c441340559a3e 0x42035c82b092e 0x1e5400d8c9f01f6) (w 0x1ac032873f192a 0xc2441988f10d6e 0x113c1aa88371046 0xc009800f00aa)) (q (w 0xc58240658c56 0xc01f817e80d7 0x113c019862b00ca 0x1940018013001e) (w 0x2a245ee403380d6 0x11201fc1810562 0x15400180130292 0x2db2019c0330c56))) (q (q (w 0x10cc458876d09ce 0x78404380f3022e 0xc007828506aa 0x20dc00980330aaa) (w 0x3c68f8284808b 0x15601980130006 0x2a433e80e30441 0x17ec08787fb0be6)) (q (w 0x261c30c88270afa 0x6c65688c1092e 0x20ac47880450d6e 0xa1441183091066) (w 0x51c1aa8003001e 0x4c019855500aa 0x784043814c808b 0x2e9a032c5550246))))) (q (q (q (q (w 0x1542aa814702ba 0x1ae00980330006 0x44c26f84270239 0xe84344407381e6) (w 0x1d616f84d50736 0x186423b84c70241 0x1acc393851f0e72 0x21635289230de2)) (q (w 0xc341cd82dd0be5 0x21fc664808511f6 0x2afc11a80751112 0x3bc5068425089a) (w 0x19400d8555028e 0xc007828500aa 0x1141aa80130066 0xb12022c06b06de))) (q (q (w 0x1d40778a0d046a 0x51c44e883706aa 0x15400980330aaa 0x182032c0031096) (w 0x2274441806502ba 0x15540a38003008a 0xd54009803300aa 0x116019801301be)) (q (w 0x9dc41e826b021d 0x9a439e40618aaa 0x1960a8834b12f2 0x3cc039892b06bd) (w 0x1d61aa823500ca 0x5444c3893700e5 0x1d441e82b50afa 0x15540f284fd0bbe)))) (q (q (q (w 0xd54030815f037e 0x114c352407386de 0x44c1af8433023a 0x8d403280f3021a) (w 0x6fc001800f050a 0x15540a38061008a 0xd54009803300aa 0x43414d809680eb)) (q (w 0x8a41138151026a 0xa1403a8bb1056a 0x1140df8003001e 0x1542aa814700c2) (w 0x1d61aa80130066 0x1094390843b0fbd 0x2db4088846701de 0x78c0f58321025e))) (q (q (w 0x1cc03a85df0b8a 0xc007828506de 0x1542aa814702be 0x4c02280090092) (w 0x1ce035803306aa 0x43408981630199 0x177c03a836502a2 0x1cc441814303ca)) (q (w 0x3c142804900d6 0x11400481bf0006 0x1542aa814700c2 0x15341aa80130066) (w 0x1aa2007c045037e 0x5c31440138a42 0x26400740178a42 0xce2db8356801f)))))) (q (q (q (q (q (w 0x66c26880e90981 0x34443d440458a6e 0x347c0018005001e 0x3c38640558132) (w 0x106020805480d7 0x2c400180ab1769 0x2c40078b3680e7 0x3c5cc807307e6)) (q (w 0x7cc0b9407380e6 0x10404c854d1042 0x2843c583c11036 0x2074001880d1016) (w 0x8c2020c073001e 0x1eb43d8802b00ee 0x143e087bb0f56 0x26405880730006))) (q (q (w 0x37a015c04107e6 0xac039800f0e1a 0xc00280ae8083 0x264015804107e6) (w 0xfcc0218a290057 0x264007802b012a 0x113c0be81468057 0x3c3d4802b1a22)) (q (w 0x1112020c003000a 0x10e00180050162 0x5ac0218a891815 0x14020802b1602) (w 0xc00280af0006 0xfcc03540058132 0x26e42af4041800a 0x16ec0a382b105f2)))) (q (q (q (w 0xac24c87491602 0x205402a80b11022 0x5ac0154043801e 0x3c00180430142) (w 0x642001c00507e6 0x26401580030082 0xa002c3970007 0xf2c001400f87c6)) (q (w 0x10614880028057 0xa021c17b0005 0x5c4001405582f2 0x1ce1dc800280d7) (w 0xa0a03ac3d10005 0xfac0014077800a 0x21e4ec8002810b 0xa044c3ef0005))) (q (q (w 0xedc001408f876a 0x25e1d580028127 0xa04cc3cf0005 0x2af4001409b8762) (w 0x2860028674813f 0x18b2052c0050cf1 0x143400140a9800a 0x2b639280028157)) (q (w 0xa057cac90005 0xebc00140b995a6 0x2fe3e180028177 0xa065c7e90005) (w 0x166c00140cf88d2 0x31e00280c681ab 0xde206bc3250005 0x30ec00140e1800a))))) (q (q (q (q (w 0x1600280bc81c7 0xa05ec2890005 0x1744001406380c6 0xe076800281d3) (w 0x38e03a88af01c5 0x3164002806f0845 0x73a002c1070d4e 0xdd444e406f80de)) (q (w 0x1c2076c81d108e 0x91440640ef86de 0x6c5e686c90f5a 0x18dc2d4853881f3) (w 0x19dc12440fb812e 0x42e16f83a9057e 0x1c0c28e8ab712b9 0x41c346876f0036))) (q (q (w 0x12ac38f80f301ee 0x212c4068bcd047a 0x43604387ad108a 0xeec03982e50a6d) (w 0x233c3598c61021f 0x4462ab8b850216 0x4e44c7871d016d 0x2084408866707da)) (q (w 0x4443e388171036 0x44616f8557170a 0x1f042d0823d0701 0xb7c08887bb0f52) (w 0x3c5c28867021a 0x4362ab80fb010e 0x233c1dd86b301d9 0x20c34e82c30006)))) (q (q (q (w 0x3c5c2810d19ea 0x3b62ab80fb010e 0x1dbc086ccbf1759 0x21c406823d1a02) (w 0x44408689988223 0x1eb4422883b1396 0x155c07d800f170a 0x125c24d81888227)) (q (w 0xdbc4048c4b047a 0x45e04382df00f2 0x3134087c10f1299 0xb7c2ab8b85022e) (w 0x32fc42e4119810e 0x108c3b987870243 0xaec048801b04b6 0x2e1408c8bab0046))) (q (q (w 0x3b42ab80fb001e 0x3b6043811305be 0x2cdc08cc5491029 0x3ec5c280ed03ae) (w 0x8f402b40ed8aae 0x1eec3d487c10b42 0x21c007811301da 0x14742098b8680af)) (q (w 0x1dfc05e801b0b6a 0x1a74094800301de 0x20c44e884710ca 0x15c3de881d19ea) (w 0x21c2ab8867170a 0x9b202bc0fb001e 0xb9403980750a9a 0x3c02b81bf0a6e))))))) (q (q (q (q (q (q (w 0xe2c2d6405781f6 0x41c3b780ed8036 0x339c5e684ab01ee 0x15c13d82a717ba) (w 0x211411e87ad13da 0x3ee043800f101a 0x109404c804717b9 0xd442a584ed0006)) (q (w 0x41c3b7801b0a42 0x20344f680f301ee 0x3e404c80188007 0xd8418685e700e6) (w 0x24b433583650c9a 0x2e1441d80030d3e 0x2114406823d01f6 0x3c2ab80870f5a))) (q (q (w 0x1dca001c9ed00ae 0x2444cf828d0a52 0x16b400d8af300fa 0x29bc478842506ca) (w 0x233c1dd86510d66 0x19dc12d86890d22 0x21c16f89ed047a 0x55c0ac806e8033)) (q (w 0x263c47e83670786 0x24409c879b0ca2 0x42c43180e30d22 0x643f0888519ce) (w 0x9ec153812504ba 0xc16f8057001e 0x43c0434019810e 0x244046828c80df)))) (q (q (q (w 0xb7c4f6825b00de 0x1c6c37b406f810e 0x152c1a88425016a 0x2364f685570036) (w 0x125c21281371735 0x41c48983bb14de 0x24403c877d011a 0x2e140378c4b047a)) (q (w 0x15c00785570032 0x21c00182df13da 0x6c08280d88033 0x3241e185ad043e) (w 0x1e2c1b2833902b2 0x4e44c788fd04b2 0x339c408866701c6 0x9ec15385f704ba))) (q (q (w 0xc16f89ed00ae 0x6440b87c7010e 0x109c09d8c5480df 0x14400e84f10d9a) (w 0x257c15e86b301e6 0x16b41b282df11e2 0x1463e380870036 0x2e1440884970231)) (q (w 0x155c00c81d700de 0x1d8c02385368033 0x1acc5378a63084a 0x1a245ec88cf0776) (w 0x15c13d82a70cee 0x8f400182df13da 0x21c00c87a90f76 0x21c16f810e808f))))) (q (q (q (q (w 0x1794380899680df 0x8f447884d50d66 0xa745c580e0811b 0x1d8c65f8bb4816b) (w 0x6c4c2808d06da 0x1bc046c0231756 0x1ea411e8047170a 0x155c00180190f76)) (q (w 0x41c0764003810e 0x1a7409484ab0efe 0x85c4458be110ca 0x15c13d8041054e) (w 0x211c67a881d0f7a 0x21c04189ed001e 0x14844fa40198006 0x4a42d7877f0c5e))) (q (q (w 0x2e140398865017a 0x27b4041832b0032 0x20743de80570aae 0xc423808719ea) (w 0xd9c1ad4003801e 0x1d402240198622 0x28a413682cb008b 0x3c0018009037e)) (q (w 0x16ec04b86368007 0xe0018557134e 0x16ec60d85fb0711 0x15e07e820a808f) (w 0x3024037c5b70c6d 0x207401580b91042 0x16640b80590e3a 0x25e03e899f0ccd)))) (q (q (q (w 0x4cc4dc85a900e5 0xe00185390056 0x155c05ec093134d 0x155c0498b848193) (w 0xf0c01985ae81b3 0xb7c13d811706ce 0x1e6c08588f118c2 0x25ac0438895108a)) (q (w 0x19a4359866d0d1e 0x138416f86c681c3 0x216c16085e701f2 0x21c10880e1047a) (w 0x2f400780d900d6 0x19ac37081070aae 0x6c519866d0d1e 0xcea071c00302aa))) (q (q (w 0xb7c02f801900ae 0x312c42f87d518c2 0x244045869d179a 0x193434786b301c6) (w 0x28cc335866d0cd2 0x3640aa80870036 0x155c00180bd001e 0x13a42138c548033)) (q (w 0x15e04384a7051a 0x1dfc079851d09dd 0x211c32d812919be 0x148c345405f810e) (w 0x17c16f87d10222 0x15c1968c55084e 0x9ec2da845f0a66 0x8f416082c308fe)))))) (q (q (q (q (q (w 0x1a3c369803d01c2 0x6401181b10cda 0x1ac0aa8087141a 0x3c06c804300aa) (w 0x662ab8003017a 0x1d8a01ecbe10dd5 0x8f4404836d0ba6 0x21c3d68be10f62)) (q (w 0x1bac3de8be1011a 0x1eb402a8043017a 0x21c00c87bb001e 0x14200cc0030aae) (w 0x20842fb845f18ae 0x204405b805b0b6a 0x1acc4338b8518c2 0x19a436b871d04f6))) (q (q (w 0xeb447e8059057a 0x205c3e385570362 0x207416f881b03ae 0x3c4068097010e) (w 0x21c00c87a90192 0x1f3a001c00302aa 0xd4a00cc20f0282 0x10e02e80f31002)) (q (w 0x10c3d987110bad 0x30542dd87530bb6 0x60447288050d6e 0x305432c800f0f5a) (w 0x10e001800f0302 0xe12028c5651765 0x15e4273853719a6 0x17407983530afa)))) (q (q (q (w 0x1eb447886b700a2 0x2eca028c087001e 0x1ec43de85490b66 0x47c0a78c6e80ab) (w 0x1ed402a80578ec6 0x219c02887b31786 0x8d446782bf04f6 0x1f0447888090d66)) (q (w 0x10c3de82df0cb2 0x21c001800f0f5a 0x1a45da40518f62 0x2c402180510156) (w 0x1ed465f805680a3 0x2eac3d687c11786 0x1ef400780230f66 0x15602880870086))) (q (q (w 0x1cd402a80690c19 0x10c3de87b10046 0x10c2021c051010e 0x14403e804312e6) (w 0x176c02e40438006 0x1acc1a240518ea6 0x3cc0d980558cd2 0x257a028c5bb00a2)) (q (w 0x1545794057886a 0x1462dd80510036 0x10623980410b61 0xc0078051007d) (w 0x1c54624403f8086 0x21a421180470056 0xfc0488bcd1756 0x10c001800f010e))))) (q (q (q (q (w 0xc2dd8a570302 0xfe4f681028057 0x13d433585fb0e51 0x26c67681b10c76) (w 0x27b443386fb02aa 0x20c08185c1019e 0x219c08140478efe 0x125c13d847100a3)) (q (w 0x3cc07b80470272 0x11442e34047810e 0xc4446083530c32 0x281c33582df0bc2) (w 0x11c0d9821112be 0x142023c0870ace 0x257c13d878301e6 0x227416f813900f2))) (q (q (w 0xd5a023c087008e 0x244c0258299016a 0x1b407980cd04b2 0x2ac28e810319da) (w 0x1fb444883ad0e3a 0xdac1b3899105be 0x159c023865b06de 0xfa023c087001e)) (q (w 0x338c3b9815501e6 0xcb42118079057a 0xac0078087008e 0x171a01fc0030086) (w 0x227430c86170a02 0x257c47885e10622 0x19ac46081071782 0x11e57986690d66)))) (q (q (q (w 0xeec14c806f06ad 0xd9c16f8c6104b2 0x1acc023865b06de 0x844336866912d6) (w 0xfc00d810715e6 0x10c001800f0ace 0x1b6201fc0870056 0x1dbc0818419083e)) (q (w 0x11e00780f301ee 0x1a2a028c5cb06a5 0x21c23f8051021a 0x19ac007884b108e) (w 0x4f441f40518366 0x3fc24b805d184a 0x18642bc84f50886 0x281c1a985e10afa))) (q (q (w 0x1b4c33588c1001e 0x258411a81b30cda 0x21c12c827b10ce 0x1e9202ac0030086) (w 0x1543458103013e 0x14412c827b10ce 0x20ec0438043008e 0xfc425802b108e)) (q (w 0x331a023c003001e 0x19ac4608bc10bc2 0x5142a4405195e6 0x2fc441f80510d16) (w 0xfc42580470036 0xfe0158043001e 0x4405184fd0241 0x100c00d86b7020e)))))))) (q (q (q (q (q (w 0xcb443484230046 0xfc0488bcd1756 0x21c0158043001e 0x1bec2e180408023) (w 0x3045838ced1116 0x3942bc403f8106 0x2fcc221802d095e 0x174041803f025a)) (q (w 0x125c238402d894e 0x23c45318365002e 0x6cc33486b3005a 0x129c146805d01e6) (w 0xac021800f0156 0xb60088003010e 0x4c58380af1115 0x152416740138a42))) (q (q (w 0x3742f38baf09ea 0x21c16f80130efe 0x1dda009c7350036 0x109424b859107a6) (w 0x5c27d87730efe 0x100c20083650776 0x1acc39a801300f2 0x2bcc33586690dc2)) (q (w 0xac021802d0036 0x20fa009c0030022 0x2ac24b800f00d2 0x3c009883b108e) (w 0x1662009c0110056 0x298c63786b30bce 0x13d429081070ee6 0x8c14687350036)))) (q (q (q (w 0x4c0488bcd0d3a 0x3c043802b0022 0x392008c0b10086 0xd941dd862909f6) (w 0x3cc009c95f1226 0xb7c0eb80ab00ba 0x5e043800f101a 0x277458380af0bed)) (q (w 0x5c05580b90026 0x3c40681d705be 0x1b1440e4013810e 0x1ea404386670026) (w 0x4e05880030022 0x334341804b00ed 0xa64676806d0c86 0x96412f867b06ee))) (q (q (w 0x3cc635895f1226 0x21c16f80ab00ba 0x90c0008076802f 0xa64321867f0d06) (w 0x244c12c825f06ee 0x2052000cc6b12be 0x44ee8b37035a 0x159c40e82df002e)) (q (w 0x203440b87c703ae 0x21c4088821001e 0x5e15884488003 0x21c3338001015e) (w 0x4400980030f52 0x24c407a40018162 0x21400040038d3e 0x4603580448003))))) (q (q (q (w 0xb2a009ca290001 0x6fc009826d0022 0x600780010012 0x4662581930ee5) (w 0x86a000c0890001 0x180410e80d7013e 0x1c6448940138002 0x2ed43008bab08fe)) (q (w 0x8e00080870596 0x169c29e85ef00e5 0xae30086330b4a 0x35403d833f0991) (w 0xe4015809900ea 0x1c00089ed0db6 0xb600081648057 0xdc5d4807b0991))) (q (w 0x1d406a85d9067e 0x87405f802d0132 0x34408f8ba70046 0x4c00380010fc6) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,2454426607009606124568040807063574),(2,4828500659719883984879414827332607612526264351),(3,5050914270235717376872097514766488),(4,1761313),(5,98967590600839),(6,136903761535090),(7,193),(8,51512250300960637877750685256005312534),(9,16711598214),(10,1085473073849581632),(11,132503366369334),(12,1360219041746509859),(13,14362787926),(14,1022662088029581465168818470943),(15,1022603459960624828984276213807),(16,105562713768000),(17,41377089701769787308854635266979667990),(18,8486511185786645037089),(19,16711876722),(20,193128923104871765245213884422),(21,338961118958644558410358143163473520107655),(23,1080969473215438912),(24,1121515066619011186),(25,61149295034321960945753504327458455586),(26,136899735003250),(29,1013415479879073825),(30,932331994083311646),(36,9150625515233726873714),(38,1117025213840277656),(41,33853797202363193859080249),(43,72840178960730163417104398),(45,1851565),(48,74962256293693968092119087),(49,131955824672880),(50,5030572429837740257951814373261448),(51,118209714733110),(56,26296202859673312393682958),(58,1548445),(64,126458938384498),(66,183),(67,46),(68,159),(71,1466523),(73,1400987),(74,12214255649),(78,16711041113),(80,3244146),(81,9150512885652033036366),(82,3276914),(83,72543814246064356996669463),(84,3342450),(86,13557194866),(87,173),(88,207),(93,15168348274),(97,299607786041985620508739362830),(98,14295646322),(99,103669853657478479409840153),(101,15168086130),(104,1121522765482541170),(105,7896026205551422775430),(106,15235260584),(109,15503908978),(111,15503990898),(115,7084346956007787855919),(116,1288072926284996630),(117,968390482211733654),(119,299607786041963093164753674254),(120,8892371085555059802159),(138,8855446067260836151329),(142,8523413684433464639535),(143,963870386419859479),(145,127008022519922),(152,97024819964834275916177430),(159,8486470661086244921458),(175,704545),(182,1117025214175830130),(183,136355616465010),(194,119311441739929),(197,14508844000472858901004305),(198,15101255794),(200,16175128690),(228,127247965455200005283831830),(229,19442231328228242143259605249863049250),(237,8265109703064537874528),(240,127008022642802),(244,5030631862445970836595770831593519),(255,31133418915283602346598425),(264,247723820377620494),(270,136904365752434),(281,23757471843),(283,86743637538542289527496718),(295,8523359645634908962930),(300,14508844018487257410486286),(322,127004197142558),(337,1080977172481572918),(340,9150404799260976144438),(357,1008911880251703329),(386,124259243548786),(400,1117015867252736089),(483,30226687643573136355033104),(495,12618009843414642122777),(529,9150512907648506642489),(530,14228750536),(538,1974321),(556,257522661221303457866307723295),(565,127006881923186),(590,132500950171782),(597,14206428078128464511811598),(604,14430134386),(662,136903694557298),(682,15504007282),(696,105563720744993),(697,108202698242195238399959087),(709,136904298930380),(734,16174915754),(742,16175014092),(743,31435871654542306642878486),(748,1121515066552057970),(764,129757875617906),(768,16712114290),(783,1008905284121591904),(784,9150593972440189042721),(812,9150449851754554531870),(813,9150666030035837517881),(819,7600878300365559554063),(824,3547423),(825,14794739135668052885538),(827,11142297321521979711530),(835,3252579),(841,3547439),(843,8265069173412978876431),(845,41210936217151951820151936521968410656),(846,8855364983772758269967),(847,10551893420373096783894),(863,16175087821),(867,8855473096552094556231),(877,112163609067634),(879,9150593972441799458873),(880,3449175),(892,9150296712869919252510),(897,3449191),(904,596758430023459518457370312736),(926,98967590600871),(960,118761685311602),(963,240186664156269352916145717279),(970,1843415),(975,136905036890226),(979,1008911880251637793),(1004,14429667442),(1009,136904701296754),(1011,8596943934656338837640),(1054,127558852329586),(1060,118761685434482),(1114,9150621011627119288416),(1118,2941215),(1120,3449209),(1127,3383599),(1129,36573843362457421347078166),(1131,36573843430029008950460454),(1142,1695883),(1144,11806425149669892284448),(1161,19647258394216945615552526),(1169,3383607),(1174,195611453197918226425913270294),(1178,3383639),(1199,19647110820264355939139598),(1200,14508844000472858901004302),(1205,3481969),(1218,8486430102296889712670),(1219,113643491624268673533354039),(1227,13208332681418425950255),(1228,1116998272919207993),(1277,26599578134303431016529942),(1286,1851597),(1299,299615645461891771489036132384),(1306,72846488039968136470396960),(1375,127008761258150),(1376,7600716159789227188321),(1389,13097638680886774136866),(1401,10551929453568162258958),(1430,1080987069697146934),(1457,1999053),(1464,8486470663288824971398),(1481,8523413693231168536719),(1485,8486511180284925698087),(1490,927847083938684992),(1491,1080987069697228864),(1492,1008925627905581208),(1498,1080987069696950302),(1540,111225640025577860217970735),(1554,6715326496793754263686),(1573,8486430115490425069607),(1574,9150620988537844391975),(1589,23878056036510077672480790),(1612,15100780697),(1627,1974460),(1631,15100747921),(1641,1720459),(1658,8855473083357954695207),(1659,72544035498842526474166311),(1670,255039526444008785631066185753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xac0aa809d13f5 0x8c0098007094a 0x34400d811f174e 0xb2c5da87e3043a) (w 0x2ea42e640078002 0x1f8c0688027000e 0x162a003c001010a 0x1804013800716c6)) (q (w 0x43ec40078002 0x784182812c8027 0x12e45b840238aaa 0x4c0008023184a) (w 0x1eec00e88628027 0x2a43438233003e 0x21c25c80670142 0x1acc46780190002))) (q (q (w 0x48c5d382df11e2 0x266400080630026 0x4e04382cb000e 0x19c400286670365) (w 0x8d421384df0dce 0x1554142824f023a 0x1600d8001010e 0x1a7440e8cf500e1)) (q (w 0x7a434d84970f7a 0x661658999174e 0x1c9c34f861b10d1 0x137c37389350ce2) (w 0x20f4235857d084e 0x32c02d800b049a 0x642aa8285000a 0x4c00d811f0642)))) (q (q (q (w 0x1c4cc8001010e 0x40b6400b8596 0x4c09180228027 0x7fc42240138002) (w 0x1eb441f883b0ede 0x7604880568033 0xf7a00fc0010321 0x1ea44c287c1018e)) (q (w 0x21a2011c7630f6a 0x64011801d146a 0x6c08f8321003e 0xb2c00585bb0026) (w 0x1c4cc8001010e 0x4e00080de8017 0x203441d8d0d1089 0x1e5400540198f5a))) (q (q (w 0x6600c876e803b 0x2444968cf712bd 0x7e37c80a30552 0x248c33380910021) (w 0x23c416f86b312be 0x207467a80ee8023 0x46008869d113a 0x1ef43dd8a270f81)) (q (w 0x266400c801f0022 0x6c08f803b009a 0x21c0058013003a 0x17e2003c085000e) (w 0xa6419c896b0066 0x244c336820d04f6 0x24434f8c6b04b2 0x21c16f85670002))))) (q (q (q (q (w 0x3a40e4866a8017 0xa14406883b1096 0x72440e40118002 0x257c33582df113a) (w 0x404380910d3e 0x21a409888f08033 0x4400c88651022 0x460008285010e)) (q (w 0x1f6407580930b79 0x22400340198972 0x1c443e040078162 0x31200ec5bb0f6a) (w 0x421286db011e 0x11b4056803c803f 0x3c003402391da 0x404287e2800f))) (q (q (w 0xae00080da804f 0x108c27e800b1095 0x44002865b0dbe 0x29c00d8001050a) (w 0x7c55f873d049a 0x2c402d8a0d0196 0x6c0008555050a 0x3c421240058056)) (q (w 0x155405d80870d7e 0x21401380050002 0x3542e1879e800b 0x4018852d0bb2) (w 0x410e800d000e 0x2b040ed400b800e 0x21fc16f8960801b 0x1ed441f8b9b0d2e)))) (q (q (q (w 0x257c0488c4a8023 0x22f44cb401f8f0e 0x1a74363889515e6 0xd9c56d40278f7a) (w 0x31ac4968233052e 0x41c57982370956 0x219467a8889004e 0x1ef4423869d0fca)) (q (w 0x2a013c0870002 0x1e04006402b810a 0x12e466980071092 0x18c09f81850002) (w 0x1400380010972 0xdbc6268c6a801b 0x2e9416f801f0846 0x6c04381070022))) (q (q (w 0x3400d8027176a 0x2c4596802b000a 0x46c2878018801b 0x4fc669849d0f02) (w 0x4600380010972 0x20ec42580031089 0x7c0e586188007 0xdbc27e80c3130e)) (q (w 0x24410884931132 0x41c34f866b1182 0x24b402984de8033 0x6411e842b0ae6) (w 0x19ac3708703091e 0x6c08380870d3e 0x108c21a801e8033 0x172404380030032)))))) (q (q (q (q (q (w 0x34008801b020e 0x2172001c0050056 0xc36f8b9b125a 0x4400d8087020e) (w 0xe002802b001a 0xc3d686590039 0xac00680110036 0xa5400b4003800a)) (q (w 0xdec1bb80a50ce6 0x1f1c00085bb0e22 0x203440a8821102e 0x14008801b0006) (w 0x214058800d0056 0x313463588688007 0x248c625835e800b 0x23c44af86b30122))) (q (q (w 0x1616f800506de 0xb5405283690ce5 0x1fc0c5807104c2 0x21143a68107047a) (w 0x1f3c420880d1096 0x1752006c001010e 0x21c2dd816f01ce 0x460038cbf0002)) (q (w 0x41c0438005004d 0x4c0008080800b 0x5c00282a2802f 0x2bc009800d0022) (w 0x465f818d0036 0x160058003000e 0x1ef2006c0010045 0x2c057849b0022)))) (q (q (q (w 0x1ec40038cbf0e86 0x2140028003001a 0x1c00080348007 0x8400a802e800b) (w 0xc0008571107e 0x20f45c987e68017 0x54a006c0010aaa 0x934134806501a6)) (q (w 0x16c065861f001a 0x1554058804900c2 0x240df8007010e 0x1d465b80050f4e) (w 0x2600080030ae2 0x25ac6048479078d 0x116421486a309f2 0x22d42e7835f11a6))) (q (q (w 0x21e400480251736 0x41c00581d306de 0x57c04a87a70166 0x32dc08a80050c42) (w 0x21c001857100ea 0x19dc02780288013 0x40421586930582 0x234c46b872f0212)) (q (w 0x13f411e857f130e 0x1ed43dd865905be 0x243d187ad050a 0x143108cb7022a) (w 0x42b8808700ea 0x57c04a87a70166 0x326400340018006 0xc2b880850002))))) (w 0xf0112 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4027,(R u1 Z8 1),(R u1 Z8 1)⟩,Z820,(R (R Z1630 u31 31) u64 64),(R u126 Z2992 126)⟩,⟨⟨Z309,Z4138,Z309,Z309⟩,(R Z1046 u53 53),(R (R Z1955 u104 104) u110 110),Z3505⟩,⟨Z528,Z1228,Z2231,Z3784⟩,⟨Z677,Z1426,Z2656,Z3937⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z901 82),(R u98 Z1740 98),Z3113⟩,⟨Z335,(R u18 Z1094 18),(R u40 Z2031 40),Z3575⟩,⟨Z551,Z1268,Z2265,Z3848⟩,⟨(R Z723 u110 110),(R u61 Z1465 61),Z2697,Z3959⟩⟩,⟨⟨⟨Z184,Z4071,Z184,Z184⟩,Z938,Z1791,Z3319⟩,⟨(R Z405 u104 104),(R (R Z1154 u31 31) u55 55),(R Z2114 u97 97),Z3632⟩,⟨Z604,(R u82 Z1316 82),Z2344,Z3896⟩,⟨Z778,Z1503,(R u126 (R u117 Z2787 117) 126),Z3979⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4107,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z981 18),(R (R Z1877 u45 45) u53 53),Z3439⟩,⟨(R u65 Z450 65),Z1192,(R (R Z2196 u47 47) u59 59),Z3719⟩,⟨(R Z643 u45 45),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3918⟩,⟨Z794,Z1547,(R u61 Z2919 61),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z826,(R u95 Z1640 95),(R u126 Z3003 126)⟩,⟨⟨Z316,Z4145,Z316,Z316⟩,(R u117 Z1058 117),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3536⟩,⟨Z532,Z1233,Z2242,Z3792⟩,⟨Z695,Z1433,Z2673,Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),Z1754,(R (R Z3122 u123 123) u128 128)⟩,⟨Z344,(R u82 Z1108 82),Z2080,Z3589⟩,⟨Z557,Z1283,Z2269,Z3860⟩,⟨Z729,(R u95 Z1474 95),(R u117 Z2736 117),Z3964⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4076,(R Z190 u66 66),(R Z190 u66 66)⟩,Z950,(R Z1796 u97 97),Z3327⟩,⟨(R u1 Z417 1),Z1167,(R u34 Z2135 34),Z3651⟩,⟨Z611,(R u82 Z1325 82),(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3901⟩,⟨Z782,Z1532,Z2859,Z3984⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z998 82),(R u109 Z1887 109),Z3460⟩,⟨Z486,Z1202,(R (R Z2217 u111 111) u123 123),Z3745⟩,⟨Z650,Z1398,(R (R Z2615 u55 55) u59 59),Z3922⟩,⟨Z805,(R u127 (R u95 Z1589 95) 127),Z2946,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),Z3071⟩,⟨⟨Z320,Z4149,Z320,Z320⟩,(R u117 Z1069 117),(R u40 Z2014 40),Z3542⟩,⟨Z542,Z1239,Z2254,Z3813⟩,⟨Z705,Z1439,Z2681,Z3947⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z914 82),Z1768,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z352,(R u82 Z1115 82),Z2093,Z3613⟩,⟨Z564,Z1288,Z2275,Z3866⟩,⟨(R (R Z748 u31 31) u47 47),Z1481,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3969⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,Z963,(R u34 Z1813 34),Z3337⟩,⟨Z429,Z1182,(R u98 Z2152 98),Z3683⟩,⟨Z616,(R u82 Z1334 82),Z2488,Z3906⟩,⟨Z786,(R u126 Z1536 126),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3988⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,(R u82 Z1008 82),(R u117 Z1894 117),Z3467⟩,⟨(R Z510 u66 66),Z1217,(R (R Z2221 u111 111) u123 123),Z3762⟩,⟨(R u109 Z654 109),Z1403,Z2623,Z3926⟩,⟨Z812,(R u127 (R u95 Z1597 95) 127),(R (R Z2959 u123 123) u125 125),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z330,Z4156,Z330,Z330⟩,(R u18 Z1081 18),(R u40 Z2020 40),Z3560⟩,⟨Z546,Z1259,Z2258,Z3829⟩,⟨(R Z719 u110 110),Z1453,Z2692,Z3954⟩⟩,⟨⟨⟨Z174,Z4065,Z174,Z174⟩,Z926,Z1781,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z400,Z1129,(R u109 Z2102 109),Z3617⟩,⟨Z593,(R u18 Z1299 18),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3872⟩,⟨(R u95 Z753 95),(R Z1498 u125 125),(R (R Z2778 u53 53) u62 62),Z3974⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,Z967,(R u98 Z1839 98),Z3412⟩,⟨(R u65 Z443 65),Z1187,Z2185,Z3691⟩,⟨Z620,Z1355,(R u34 (R u18 Z2551 18) 34),Z3912⟩,⟨Z790,(R u126 Z1541 126),(R (R Z2911 u104 104) u128 128),Z3995⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4133,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1021,(R u40 (R u34 Z1917 34) 40),Z3493⟩,⟨Z519,Z1224,Z2226,Z3769⟩,⟨(R u109 Z663 109),Z1411,(R (R Z2645 u119 119) u123 123),Z3932⟩,⟨Z816,Z1606,(R (R Z2964 u123 123) u125 125),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4028,(R u1 Z12 1),(R u1 Z12 1)⟩,Z821,(R (R Z1631 u31 31) u64 64),Z2995⟩,⟨⟨Z310,Z4139,Z310,Z310⟩,(R Z1048 u53 53),Z1958,Z3517⟩,⟨Z529,Z1229,Z2233,Z3787⟩,⟨Z681,Z1428,Z2665,Z3938⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z902 82),(R u98 Z1742 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z336,Z1100,(R u40 Z2033 40),Z3577⟩,⟨Z554,Z1277,Z2266,Z3849⟩,⟨Z724,(R u61 Z1466 61),Z2699,Z3961⟩⟩,⟨⟨⟨Z185,Z4072,Z185,Z185⟩,Z941,Z1792,Z3321⟩,⟨Z406,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),Z3635⟩,⟨Z605,(R u82 Z1319 82),(R (R Z2354 u45 45) u62 62),Z3897⟩,⟨Z779,Z1514,(R u126 (R u117 Z2788 117) 126),Z3981⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4108,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z983 18),(R u109 Z1880 109),Z3445⟩,⟨(R u65 Z452 65),Z1197,Z2198,Z3721⟩,⟨Z645,(R Z1391 u123 123),(R u98 (R u82 Z2586 82) 98),Z3919⟩,⟨Z795,(R u127 (R u95 Z1583 95) 127),Z2922,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z827,Z1643,(R u126 Z3004 126)⟩,⟨⟨Z317,Z4146,Z317,Z317⟩,(R u117 Z1059 117),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3538⟩,⟨Z534,Z1234,Z2250,Z3794⟩,⟨Z700,Z1436,Z2678,Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z909 82),Z1763,(R u63 (R u61 Z3137 61) 63)⟩,⟨Z345,(R u82 Z1109 82),(R Z2085 u45 45),Z3591⟩,⟨Z558,Z1285,Z2270,Z3861⟩,⟨Z735,(R u95 Z1475 95),(R u117 Z2745 117),Z3965⟩⟩,⟨⟨⟨Z194,Z4077,Z194,Z194⟩,Z952,(R Z1798 u97 97),Z3328⟩,⟨(R u1 Z420 1),(R u95 Z1169 95),(R u34 Z2137 34),Z3665⟩,⟨Z612,(R u82 Z1328 82),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3902⟩,⟨Z783,(R u126 Z1533 126),(R u40 Z2878 40),Z3985⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,(R u82 Z999 82),(R u117 Z1888 117),Z3463⟩,⟨Z489,Z1212,(R Z2218 u111 111),Z3756⟩,⟨(R u109 Z651 109),Z1399,(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨Z807,(R u127 (R u95 Z1592 95) 127),Z2947,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4039,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),Z3091⟩,⟨⟨Z322,Z4150,Z322,Z322⟩,Z1070,(R u40 Z2016 40),Z3543⟩,⟨Z543,Z1247,Z2255,Z3823⟩,⟨Z709,Z1440,Z2682,Z3949⟩⟩,⟨⟨⟨Z139,Z4061,Z139,Z139⟩,(R u82 (R Z916 u66 66) 82),Z1777,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z353,(R u82 Z1119 82),Z2094,Z3614⟩,⟨Z565,(R u18 Z1290 18),(R u109 Z2320 109),Z3868⟩,⟨(R (R Z749 u31 31) u47 47),(R u95 Z1484 95),(R (R u117 Z2751 117) u125 125),Z3970⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4091,(R u1 Z212 1),(R u1 Z212 1)⟩,Z964,(R u98 Z1827 98),Z3339⟩,⟨(R u65 Z434 65),Z1184,(R u98 Z2157 98),Z3684⟩,⟨Z617,Z1337,(R Z2513 u53 53),Z3907⟩,⟨Z787,Z1538,(R (R Z2907 u119 119) u128 128),Z3991⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,(R u82 Z1009 82),(R u117 (R u109 Z1898 109) 117),Z3488⟩,⟨Z512,Z1218,(R (R Z2222 u111 111) u123 123),Z3763⟩,⟨(R u109 Z657 109),Z1404,Z2630,Z3928⟩,⟨Z813,(R u127 (R u95 Z1598 95) 127),(R (R Z2960 u123 123) u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z331,Z4162,Z331,Z331⟩,(R u18 Z1082 18),(R u40 Z2021 40),Z3561⟩,⟨Z547,Z1260,Z2259,Z3830⟩,⟨(R Z720 u110 110),(R u61 Z1454 61),Z2693,Z3955⟩⟩,⟨⟨⟨Z175,Z4067,Z175,Z175⟩,Z934,Z1782,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨(R Z401 u104 104),Z1141,(R u109 Z2103 109),Z3618⟩,⟨Z594,(R u18 Z1303 18),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3875⟩,⟨(R u95 Z764 95),Z1500,(R u126 (R u117 Z2781 117) 126),Z3975⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4103,(R u65 Z226 65),(R u65 Z226 65)⟩,Z969,(R u98 Z1841 98),Z3422⟩,⟨(R u65 Z446 65),Z1189,(R (R Z2191 u47 47) u59 59),Z3704⟩,⟨Z621,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨Z791,(R u126 Z1542 126),Z2912,Z3996⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4134,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1023,(R u98 Z1937 98),Z3495⟩,⟨Z522,Z1225,Z2228,Z3771⟩,⟨(R u109 Z664 109),Z1412,(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨Z817,Z1617,Z2965,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z822,(R u95 Z1633 95),(R u126 Z2997 126)⟩,⟨⟨Z314,Z4141,Z314,Z314⟩,(R u117 Z1053 117),(R (R Z1984 u47 47) u55 55),Z3524⟩,⟨Z530,Z1230,Z2235,Z3789⟩,⟨Z690,Z1429,Z2670,Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z341,(R u82 Z1103 82),Z2064,Z3578⟩,⟨Z555,Z1280,Z2267,Z3854⟩,⟨Z725,(R u61 Z1467 61),(R u117 Z2732 117),Z3962⟩⟩,⟨⟨⟨Z186,Z4073,Z186,Z186⟩,Z948,(R Z1794 u97 97),Z3324⟩,⟨(R u1 Z411 1),(R u95 Z1157 95),(R u34 Z2122 34),Z3639⟩,⟨Z606,(R u82 Z1322 82),Z2435,Z3899⟩,⟨Z780,(R Z1525 u62 62),(R u126 Z2793 126),Z3982⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z985 18),(R u117 Z1881 117),Z3449⟩,⟨Z455,Z1199,Z2200,Z3722⟩,⟨Z646,Z1394,(R u98 (R u82 Z2587 82) 98),Z3920⟩,⟨Z796,(R u127 (R u95 Z1586 95) 127),(R u61 Z2930 61),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z833 1) 18),(R Z1658 u128 128),(R u126 Z3010 126)⟩,⟨⟨Z318,Z4147,Z318,Z318⟩,(R u117 Z1064 117),(R (R Z2010 u111 111) u119 119),Z3539⟩,⟨Z539,Z1235,Z2252,Z3799⟩,⟨Z702,Z1437,Z2679,Z3945⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4057,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z910 82),Z1764,(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨Z346,(R u82 Z1113 82),(R Z2089 u45 45),Z3596⟩,⟨Z559,Z1286,Z2271,Z3863⟩,⟨(R Z745 u31 31),(R u95 Z1476 95),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3966⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4079,(R u1 Z205 1),(R u1 Z205 1)⟩,Z953,Z1799,Z3333⟩,⟨(R u1 Z423 1),(R u95 Z1172 95),(R u98 Z2145 98),Z3670⟩,⟨Z613,(R u82 Z1329 82),(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3903⟩,⟨Z784,Z1534,(R (R Z2881 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨Z275,Z4116,Z275,Z275⟩,(R u82 Z1000 82),(R u117 (R u109 Z1892 109) 117),Z3464⟩,⟨Z497,Z1214,(R (R Z2219 u111 111) u123 123),Z3758⟩,⟨Z652,Z1400,(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨Z808,(R u127 (R u95 Z1594 95) 127),Z2948,Z4013⟩⟩⟩,⟨⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z328,Z4154,Z328,Z328⟩,Z1076,(R u40 Z2017 40),Z3553⟩,⟨Z544,Z1248,Z2256,Z3826⟩,⟨Z714,Z1442,Z2690,Z3950⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,Z917,Z1778,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z382,(R u82 Z1120 82),(R u109 Z2096 109),Z3615⟩,⟨Z588,(R u18 Z1293 18),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3869⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1485 95),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3972⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4095,(R u1 Z213 1),(R u1 Z213 1)⟩,Z965,(R u98 Z1828 98),Z3384⟩,⟨(R u65 Z440 65),Z1185,(R Z2166 u110 110),Z3686⟩,⟨Z618,Z1341,(R u117 Z2525 117),Z3909⟩,⟨Z788,(R u126 Z1539 126),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3993⟩⟩,⟨⟨⟨Z289,Z4121,Z289,Z289⟩,(R u82 Z1011 82),(R u40 (R u34 Z1906 34) 40),Z3489⟩,⟨Z513,Z1222,Z2223,Z3764⟩,⟨(R u109 Z659 109),Z1406,(R (R Z2641 u119 119) u123 123),Z3929⟩,⟨Z814,(R u127 (R u95 Z1599 95) 127),(R (R Z2961 u123 123) u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z894 18),(R u98 Z1737 98),Z3111⟩,⟨⟨Z332,Z4163,Z332,Z332⟩,(R u18 Z1083 18),(R u40 Z2025 40),Z3572⟩,⟨Z548,Z1265,Z2261,Z3832⟩,⟨(R Z721 u110 110),(R u61 Z1456 61),Z2694,Z3957⟩⟩,⟨⟨⟨Z176,Z4068,Z176,Z176⟩,Z935,Z1789,Z3317⟩,⟨(R Z402 u104 104),(R (R Z1151 u31 31) u55 55),Z2106,Z3619⟩,⟨Z598,(R u18 Z1306 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3881⟩,⟨(R Z772 u111 111),Z1501,(R u117 Z2782 117),Z3977⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4105,(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,(R Z1850 u104 104),Z3428⟩,⟨(R u65 Z447 65),Z1190,(R (R Z2193 u47 47) u59 59),Z3706⟩,⟨Z630,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨Z792,(R u126 Z1545 126),(R u61 Z2917 61),Z3999⟩⟩,⟨⟨⟨Z300,Z4135,Z300,Z300⟩,Z1025,(R u98 Z1938 98),Z3496⟩,⟨Z524,Z1226,Z2229,Z3773⟩,⟨Z665,Z1413,Z2647,Z3934⟩,⟨Z818,(R (R Z1628 u31 31) u64 64),Z2968,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,Z823,(R u95 Z1634 95),(R u126 Z2998 126)⟩,⟨⟨Z315,Z4142,Z315,Z315⟩,Z1057,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3527⟩,⟨Z531,Z1232,Z2239,Z3791⟩,⟨Z692,Z1432,Z2671,Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4053,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z906 82),Z1746,(R (R Z3120 u123 123) u128 128)⟩,⟨Z342,(R u82 Z1107 82),Z2067,Z3579⟩,⟨Z556,Z1282,Z2268,Z3858⟩,⟨Z726,(R Z1468 u31 31),(R u117 Z2733 117),Z3963⟩⟩,⟨⟨⟨Z187,Z4075,Z187,Z187⟩,Z949,(R Z1795 u97 97),Z3325⟩,⟨(R u1 Z414 1),(R u95 Z1160 95),(R u34 Z2134 34),Z3641⟩,⟨Z607,(R u82 Z1323 82),(R (R Z2458 u47 47) u64 64),Z3900⟩,⟨Z781,(R u126 Z1530 126),(R u126 Z2794 126),Z3983⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z997 82),(R u117 (R u109 Z1886 109) 117),Z3452⟩,⟨(R Z483 u2 2),Z1200,Z2211,Z3724⟩,⟨(R u109 Z648 109),Z1395,Z2594,Z3921⟩,⟨Z797,(R u127 (R u95 Z1588 95) 127),(R u61 Z2931 61),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),Z3015⟩,⟨⟨Z319,Z4148,Z319,Z319⟩,(R u117 Z1065 117),(R u40 Z2013 40),Z3540⟩,⟨Z541,Z1236,Z2253,Z3800⟩,⟨Z703,Z1438,Z2680,Z3946⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z912 82),Z1765,(R u126 Z3221 126)⟩,⟨Z347,(R u82 Z1114 82),(R u109 Z2091 109),Z3602⟩,⟨Z562,Z1287,Z2273,Z3864⟩,⟨(R (R Z747 u31 31) u47 47),Z1479,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3967⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,Z962,(R u40 (R u34 Z1811 34) 40),Z3335⟩,⟨(R u1 Z424 1),(R Z1178 u119 119),(R u98 Z2151 98),Z3680⟩,⟨Z615,(R u82 Z1332 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3904⟩,⟨Z785,(R u126 Z1535 126),Z2898,Z3987⟩⟩,⟨⟨⟨Z276,Z4117,Z276,Z276⟩,(R u82 Z1007 82),(R u109 Z1893 109),Z3465⟩,⟨Z498,Z1215,(R Z2220 u123 123),Z3760⟩,⟨(R u109 Z653 109),Z1401,(R (R Z2620 u55 55) u59 59),Z3925⟩,⟨Z810,(R u127 (R u95 Z1595 95) 127),Z2958,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z329,Z4155,Z329,Z329⟩,(R u18 Z1077 18),(R u40 Z2019 40),Z3559⟩,⟨Z545,Z1251,Z2257,Z3828⟩,⟨Z718,Z1447,Z2691,Z3952⟩⟩,⟨⟨⟨Z173,Z4063,Z173,Z173⟩,Z922,Z1780,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z391,(R u82 Z1121 82),(R u109 Z2097 109),Z3616⟩,⟨Z590,(R u18 Z1297 18),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3870⟩,⟨Z752,(R u95 Z1487 95),Z2753,Z3973⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4097,(R u65 Z221 65),(R u65 Z221 65)⟩,Z966,(R u98 Z1829 98),Z3403⟩,⟨(R u65 Z441 65),Z1186,Z2170,Z3688⟩,⟨Z619,Z1344,(R Z2538 u97 97),Z3911⟩,⟨Z789,Z1540,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3994⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,(R u82 Z1012 82),(R u40 (R u34 Z1916 34) 40),Z3491⟩,⟨Z518,Z1223,Z2224,Z3765⟩,⟨(R u109 Z660 109),Z1407,(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨Z815,(R u95 Z1600 95),(R Z2963 u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),Z3112⟩,⟨⟨Z333,Z4165,Z333,Z333⟩,(R u18 Z1087 18),(R u40 Z2028 40),Z3574⟩,⟨Z550,Z1267,Z2262,Z3847⟩,⟨(R Z722 u110 110),(R u61 Z1457 61),Z2696,Z3958⟩⟩,⟨⟨⟨Z177,Z4070,Z177,Z177⟩,Z936,Z1790,Z3318⟩,⟨(R Z404 u104 104),(R (R Z1153 u31 31) u55 55),(R u109 Z2109 109),Z3620⟩,⟨Z599,(R u18 Z1308 18),Z2342,Z3895⟩,⟨Z777,Z1502,(R u117 Z2783 117),Z3978⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4106,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z972 18),Z1852,Z3434⟩,⟨(R u65 Z449 65),Z1191,(R (R Z2195 u47 47) u59 59),Z3716⟩,⟨Z632,(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨Z793,(R u126 Z1546 126),(R u61 Z2918 61),Z4000⟩⟩,⟨⟨⟨Z308,Z4137,Z308,Z308⟩,Z1037,(R u98 Z1950 98),Z3498⟩,⟨Z525,Z1227,Z2230,Z3774⟩,⟨Z671,Z1424,Z2652,Z3936⟩,⟨Z819,(R (R Z1629 u31 31) u64 64),(R Z2990 u62 62),Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
