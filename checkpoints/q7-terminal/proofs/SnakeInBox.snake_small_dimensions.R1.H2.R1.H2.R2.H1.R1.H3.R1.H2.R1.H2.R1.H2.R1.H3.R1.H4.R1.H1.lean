import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit033455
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
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 54 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 54) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 54 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 54, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 54, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 54 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit033455
namespace Q7.Orbit033455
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
    (ports : Ports p a b c d e len = [0, 54, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit033455
namespace Cert033455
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
end Cert033455
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert033455
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 4496334851) (leaf 2348965891)) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 108312969519237) (leaf 7231862348606289805445)) (.fork (leaf 1122313) (leaf 13745036271621)))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521)))))
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 79791760605869320014209030) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)) (.fork (leaf 7527046286980775231620) (.fork (leaf 14) (leaf 142))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2080514063) (leaf 668511196964823405281633452038)) (.fork (leaf 10671497359) (leaf 62266099888738968980766854))) (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 18143082831885) (leaf 26939175854093)))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 18143082831881)) (.fork (leaf 26939175854089) (leaf 44531361898505))) (.fork (.fork (leaf 26940249612303) (leaf 44532435656719)) (.fork (leaf 44533509398543) (leaf 82209907429036952849055752)))))
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (.fork (leaf 88520417992841) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 97317584773263)))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 114910844559503)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 45631141994499) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 116008611373187) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46731190509587)))))
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))))
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 47830433718291) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 47830836371475) (leaf 47832446984211))) (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782145171)))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 6715326495144419672198)) (.fork (leaf 7895918115861830975622) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 13745439023113)))))
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31337759301653) (leaf 48929945346069)) (.fork (leaf 18143619768329) (leaf 31338296188951))) (.fork (.fork (leaf 48930482233367) (leaf 31337759301641)) (.fork (leaf 48929945346057) (leaf 18143619751945)))) (.fork (.fork (.fork (leaf 31338296188949) (leaf 48930482233365)) (.fork (leaf 31337759285257) (leaf 48929945329673))) (.fork (.fork (leaf 48932092846101) (leaf 31338296188937)) (.fork (leaf 48930482233353) (.fork (leaf 48932092911641) (leaf 84626873552489231146975240))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 101715094462601) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007063) (leaf 88520954912905)) (.fork (leaf 101715631349909) (.fork (leaf 119307817394325) (leaf 101715094446217))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771))) (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50029725442067) (.fork (leaf 50031738724379) (leaf 50029859659795))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85231410240267290920763402) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147)))) (.fork (.fork (.fork (leaf 102814874558611) (leaf 120407060603027)) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 6862900449933387776138)))))
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))) (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 18143888236557) (leaf 33537319477275)))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (leaf 33537051025421))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 18143888187405) (.fork (leaf 33537319477269) (leaf 51129505521685))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33537319477261) (leaf 51129505521677)) (.fork (leaf 51131384602653) (leaf 33537050976269))) (.fork (.fork (leaf 51129237020685) (leaf 51131384569877)) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 86322065875085) (leaf 103914386186389)))))
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121508719730843) (leaf 88521223348365))) (.fork (.fork (leaf 103914386137229) (leaf 121506572181645)) (.fork (leaf 121508719730837) (leaf 121508719730829)))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 18144022421519))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34636831121423) (leaf 52229017165839)) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431759)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 88521357615247)) (.fork (leaf 88521357582479) (leaf 105014166282383))) (.fork (.fork (leaf 122606352326799) (leaf 87421577519247)) (.fork (leaf 105014032031887) (leaf 122606218076303)))))
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592719) (leaf 8191210140627843104918))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 35736342749213) (leaf 53328528793629)))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87045020344130017658339344) (leaf 87046200935750735069642768)) (.fork (leaf 87046201075363972919820304) (leaf 87046201075363972919787536)))) (.fork (.fork (.fork (leaf 88521357631641) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 106113677910169))) (.fork (.fork (leaf 123705863954585) (leaf 123708011454623)) (.fork (leaf 88521223381137) (leaf 106113677893777)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454609))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 98417364983939) (leaf 124805644050563))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124805778268291) (leaf 98417767637123))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523)))) (.fork (.fork (.fork (leaf 29139809902627) (leaf 55528088969251)) (.fork (leaf 29140078338083) (leaf 55528357404707))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))))
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 56627600613411) (leaf 56628540153895)))))
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (leaf 100616656707747))) (.fork (.fork (leaf 127004935774371) (leaf 127005875314855)) (.fork (leaf 127005875298467) (leaf 6715398561535624495238)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 8486322024707362447494)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 26940786663461) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 31339370061863) (leaf 26940786663433))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727649128487) (leaf 31338833174537)) (.fork (leaf 57727112241161) (leaf 26940786647049))) (.fork (.fork (leaf 57727649128485) (leaf 31338833158153)) (.fork (leaf 57728185999397) (leaf 57727112224777)))) (.fork (.fork (.fork (leaf 31339370061833) (leaf 57728186064937)) (.fork (leaf 57727649128457) (leaf 57728185999369))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))))
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128104447402121) (leaf 101716705222821))) (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 101716168319113) (.fork (leaf 128104447385737) (leaf 128105521225897))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (.fork (leaf 1400875) (leaf 32438613270563)) (.fork (leaf 58826892337187) (leaf 58827831877675))) (.fork (.fork (leaf 58827831861283) (leaf 90067113590792198824411146)) (.fork (leaf 90068884478223274941366282) (.fork (leaf 90068884532267570048622602) (leaf 90068884532267569981440010))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (leaf 129205167022243))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 33538393350187) (leaf 26941055131661))) (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 59926403964941) (leaf 26941055082509))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926672416805) (leaf 59927477755949)) (.fork (leaf 59926672416781) (leaf 33538124849165))) (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390292645) (leaf 103915728511147)) (.fork (leaf 97318390292621) (leaf 130304007577771)))))
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 97318390243469) (leaf 130304007577765)))) (.fork (.fork (.fork (leaf 130304007577741) (leaf 103915460010125)) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1450033) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 91882494582086001678942224) (leaf 91882494649641645491191824))) (.fork (.fork (leaf 91882494649641645491159056) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321)))))
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 8855301943827497320616)))) (.fork (.fork (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592)) (.fork (leaf 8855301943827497287824) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 1482805) (leaf 33538930286643)))))
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339638579221) (leaf 33538661834789)) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (.fork (leaf 33538930286629) (leaf 33538930286613)) (.fork (leaf 31339638464533) (leaf 33538661720085)))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447603) (.fork (leaf 101716973740197) (leaf 101716973740181))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 99517816152213) (leaf 103916265447589))) (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 134702591025301) (leaf 103915996881045)))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 31339772796951)) (.fork (leaf 34638441930775) (leaf 30239992635415))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 101717107957911))) (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 135802505339063) (.fork (leaf 101717107859607) (leaf 105015642841255))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 31339772813337)))))
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641436780481776877608)) (.fork (leaf 94300641405253634983526424) (leaf 94300641436780481776779288))) (.fork (.fork (leaf 94300641436780481642561560) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 106115288703145)))))
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 7084382990303170461848)) (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008))) (.fork (.fork (leaf 9150418326558640242840) (leaf 9150449853405433495704)) (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 34638710399003))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064487963) (leaf 34638576115755)) (.fork (leaf 34638576115739) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 32439015923739)) (.fork (leaf 67623924883483) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 105016045559987)) (.fork (leaf 105016045559979) (leaf 105016045559963)))))
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138001528627387) (leaf 138001394393259)) (.fork (leaf 105015911276715) (leaf 105015911211163))) (.fork (.fork (leaf 138001528610987) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 35738222026781))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724)) (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 106115557187741) (leaf 139101174472891)))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 139100906021045) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 139100905906333) (leaf 7084401006900703232156)))) (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 9298023808194401697948)) (.fork (leaf 9298023808194401632412) (leaf 9298010295745849426076))) (.fork (.fork (leaf 9298023808193998979228) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244511)))))
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 34638576148511))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705567)) (.fork (leaf 69823216672799) (leaf 96114251527134608856825886)))) (.fork (.fork (.fork (leaf 96114251527134608588390430) (leaf 96114251522628260181950494)) (.fork (leaf 106115691405495) (leaf 106115691405471))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117023) (leaf 105015911309471))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551866527)) (.fork (leaf 140200551833759) (leaf 7084410014100092207262))) (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646)))) (.fork (.fork (.fork (leaf 1581121) (leaf 35738356260913)) (.fork (leaf 35738356260897) (leaf 70922862583869))) (.fork (.fork (leaf 35738356228129) (leaf 70922862583865)) (.fork (leaf 35738356162593) (leaf 70922862583857)))))
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862583841) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 35738221944865))) (.fork (.fork (leaf 70922862567473) (leaf 70922862567457)) (.fork (leaf 35737953509409) (leaf 70922862534705)))) (.fork (.fork (.fork (leaf 70922862534689) (leaf 70922862469153)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 106115691421873))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744829) (leaf 106115691389105)) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 106115691323553) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 106115557171377)))) (.fork (.fork (.fork (leaf 141300197728441) (leaf 106115557105825)) (.fork (leaf 141300197728433) (leaf 141300197728417))) (.fork (.fork (leaf 141300197695665) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)))))
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1597507))) (.fork (.fork (leaf 39037293846531) (leaf 54430456635395)) (.fork (leaf 41236451319811) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 97322144410151951708749891)) (.fork (leaf 109414629007491) (leaf 111613652263043))) (.fork (.fork (leaf 116011698774147) (leaf 124807791796355)) (.fork (leaf 111613786480771) (.fork (leaf 116011832991875) (leaf 124807926014083))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116012101427331) (leaf 124808194449539)) (.fork (leaf 8338874188302428700867) (leaf 1613893))) (.fork (.fork (leaf 42336097181763) (leaf 46734143692867)) (.fork (leaf 55530236715075) (leaf 46734412128323)))) (.fork (.fork (.fork (leaf 55530505150531) (leaf 55531042021443)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 55530236715013)))))
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 112713432342723) (leaf 117111478853827)))) (.fork (.fork (.fork (leaf 125907571876035) (leaf 117111747289283)) (.fork (leaf 125907840311491) (leaf 125908377182403))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))) (.fork (.fork (.fork (leaf 8412670172895966150788) (leaf 8412670172896167501956)) (.fork (leaf 1630279) (leaf 47833655337027))) (.fork (.fork (leaf 56629748359235) (leaf 56630687899719)) (.fork (leaf 56630687883331) (leaf 98530627489893313900199942)))))
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768226848774)) (.fork (leaf 98531217821735768159698950) (leaf 118210990497987))) (.fork (.fork (leaf 127007083520195) (leaf 127008023060679)) (.fork (leaf 127008023044291) (leaf 7896134315035445444742)))) (.fork (.fork (.fork (leaf 8486430125394151096454) (leaf 8486466157489772093574)) (.fork (leaf 8486466157489704943750) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57729259986953)) (.fork (leaf 57729796874309) (leaf 44535120437257))) (.fork (.fork (leaf 48933166948361) (leaf 57729259970569)) (.fork (leaf 57730333810761) (leaf 57729796874249)))) (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))))
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128106595147913) (leaf 119311039013061)))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 114912455598217)) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107668971721)) (.fork (leaf 119311039013001) (.fork (leaf 128107132035209) (leaf 128107668906121))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443769540) (leaf 7969930299079227113608)) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288))) (.fork (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096)) (.fork (leaf 1663051) (leaf 50032947060803)))) (.fork (.fork (.fork (leaf 58829040083011) (leaf 58829979623499)) (.fork (leaf 99739700883462732043010058) (leaf 99740291179273090748661770))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 120410282221763)) (.fork (leaf 129206375243971) (leaf 129207314784459)))))
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129207314768067) (leaf 8043708269824413548682)) (.fork (leaf 8634004080183119200394) (leaf 8634058124478226456714))) (.fork (.fork (leaf 8634058124478159274122) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 59928820162635)))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 59928551710789)) (.fork (leaf 42336231399437) (leaf 51132458688525))) (.fork (.fork (leaf 59928551710733) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 59928820162573))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (leaf 59929625468941))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 121510062301381) (leaf 130306155323589))) (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 121510062301325) (leaf 130306155323533)))) (.fork (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 130305886822541) (leaf 130306960629901))) (.fork (.fork (leaf 8707854109071898132676) (leaf 8117504253868195217548)) (.fork (leaf 8707800064226900869260) (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62128917192721)) (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312))) (.fork (.fork (leaf 101553901350691461298454544) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449)))))
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 1728595))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530563) (.fork (leaf 63227623530515) (leaf 63228026216531))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227757748291) (leaf 63227757748243)) (.fork (leaf 63228026183747) (leaf 63228026183699))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691523) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909251)) (.fork (leaf 133605092909203) (leaf 133605361344707))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076883)))))
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933972369429) (leaf 51132995625029)) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237843) (.fork (leaf 119311307530437) (leaf 119311307530389))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510330785941)) (.fork (leaf 117112149942421) (leaf 121510599237829))) (.fork (.fork (leaf 121510599237781) (leaf 119311307415701)) (.fork (leaf 134704738771093) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 48934106488855) (leaf 65426915254295))) (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 122610110882003) (.fork (leaf 119311441748167) (leaf 122610110881991))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804653084887) (leaf 122610110881943)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 135804116066455)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 103972048137830297449857048) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (leaf 119311441666201)))))
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189211)) (.fork (leaf 52232909905995) (leaf 52232909840411))) (.fork (.fork (leaf 67626341195803) (leaf 50033349713947)) (.fork (leaf 67626072629275) (leaf 104576584825608357357961290)))) (.fork (.fork (.fork (leaf 104575551798932480008470554) (leaf 104576584825608357357961242)) (.fork (leaf 104576584825608357357895706) (leaf 104576584816600607743361050))) (.fork (.fork (leaf 104576584825607806998102042) (leaf 122610379350227)) (.fork (leaf 122610379350219) (leaf 138003676373211)))))
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733439179)) (.fork (leaf 121510733439131) (leaf 138003542139083))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066955) (leaf 122610245066907)))) (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 138003676356763) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675210) (leaf 8191345281055680184474)) (.fork (leaf 9224371956933029675162) (.fork (leaf 9224371956933029609626) (leaf 9224362949183415074970))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224371956382669815962) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 51133398294605) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605901)) (.fork (leaf 51133398229021) (leaf 68725718605853))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741)))))
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (leaf 105181121531399715726983196)))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 105181121517887267174711324)) (.fork (leaf 105181121531399715324264476) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 123709890977949) (.fork (leaf 121510733455565) (leaf 139103053766869))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766861)) (.fork (leaf 121510733389981) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451415) (leaf 52232909938719))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 105785658228184424395685918) (.fork (leaf 105785658223678075989245982) (leaf 123710025195735))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051153)))))
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 53332690051105)) (.fork (leaf 70925010329689) (leaf 53332690018337))) (.fork (.fork (leaf 70925010329681) (leaf 53332689952801)) (.fork (leaf 70925010329633) (leaf 70925010313305)))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 70925010313297)) (.fork (leaf 53332555735073) (leaf 70925010313249))) (.fork (.fork (leaf 70925010280529) (leaf 53332287299617)) (.fork (leaf 70925010280481) (.fork (leaf 70925010214945) (leaf 106390194929471084095537232))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (leaf 141302345490653)))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123710025179345)) (.fork (leaf 141302345490649) (leaf 123710025179297))) (.fork (.fork (leaf 141302345490641) (leaf 123710025113761)) (.fork (leaf 141302345490593) (leaf 123709890961617)))))
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345474265) (leaf 123709890961569)) (.fork (leaf 141302345474257) (leaf 123709890896033))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 141302345375905)))) (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 1859683) (.fork (leaf 63228831637603) (leaf 63229100073059))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228697403459) (leaf 63228697403427)) (.fork (leaf 63228831621187) (leaf 63228831621155))) (.fork (.fork (leaf 63229100056643) (leaf 63229100056611)) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564419)) (.fork (leaf 133606032564387) (leaf 133606166782147))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217603)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))))
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 55531981545509) (leaf 59930430971973)))) (.fork (.fork (.fork (leaf 59930430971941) (leaf 57731139018789)) (.fork (leaf 59930162274341) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 130307766132901)))) (.fork (.fork (.fork (leaf 134705812644037) (leaf 128108474179749)) (.fork (leaf 134706081079493) (leaf 134706081079461))) (.fork (.fork (leaf 130307497435301) (leaf 134705543946405)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 61029942616135) (leaf 61029942616103)))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65428391780391) (leaf 61029808136231))) (.fork (.fork (leaf 108203214755541699262988326) (leaf 131407277777123)) (.fork (leaf 135805726957799) (.fork (leaf 131407277777095) (leaf 131407277777063))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805726941383) (leaf 135805726941351))) (.fork (.fork (leaf 131407143297191) (leaf 9076843046387410583718)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 57731273498697) (leaf 57731273498665)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497)))))
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 136904835916005) (leaf 128108608659657))) (.fork (.fork (leaf 128108608659625) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 61030211084387)))))
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 61030211084331)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 61030076604459) (leaf 109412288167125515646877738)) (.fork (leaf 131407546245347) (leaf 138004750246123)))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 131407546245291)) (.fork (leaf 131407411962059) (leaf 131407411962027))) (.fork (.fork (leaf 138004750229707) (leaf 138004750229675)) (.fork (leaf 131407411765419) (.fork (leaf 9224435015574619766954) (leaf 1941613))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189709)) (.fork (leaf 59930565189677) (leaf 68726792478797))) (.fork (.fork (leaf 68726792478765) (leaf 59930564993069)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005)))))
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 110016824881924623630434348) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350669) (leaf 130307900350637)) (.fork (leaf 139104127639757) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 110) (leaf 238)))) (.fork (.fork (.fork (leaf 7584211051) (leaf 7584211047)) (.fork (leaf 8523751535) (leaf 7449960551))) (.fork (.fork (leaf 8523735147) (leaf 8523735143)) (.fork (leaf 906210194052786852395701878830) (.fork (leaf 16175194347) (leaf 16175194343))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17114734831) (leaf 16040943847)) (.fork (leaf 17114718443) (leaf 17114718439))) (.fork (.fork (leaf 76775645059173302417342638) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 70926084202601) (leaf 62129856913489))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202577)) (.fork (leaf 70926084202545) (.fork (leaf 62129856716849) (leaf 111225898279994892218925104))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 132507192074417) (leaf 141303419363537)))) (.fork (.fork (.fork (leaf 141303419363505) (leaf 132507191877809)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))))
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))))
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083)))) (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215895)))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421719) (leaf 140204310421687)))))
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376855) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 9372063017957162926262))) (.fork (.fork (leaf 2039929) (leaf 70926621139033)) (.fork (leaf 66528440295513) (leaf 66528305946681)))) (.fork (.fork (.fork (leaf 70926621024345) (leaf 70926621024313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956299993) (leaf 141303956299961)) (.fork (leaf 136905775456473) (leaf 136905775456441))) (.fork (.fork (leaf 136905775325369) (leaf 141303956283625)) (.fork (leaf 141303956283609) (leaf 141303956283577)))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504219)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067032763))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665179) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 70926889607277)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 70926889607229)) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (.fork (leaf 70926889558125) (leaf 70926889492573)) (.fork (leaf 70926889492541) (leaf 70926889361469)))))
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))) (.fork (.fork (.fork (leaf 141304224768221) (leaf 141304224768189)) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (.fork (leaf 139105067049149) (leaf 141304224719085)) (.fork (leaf 141304224719069) (.fork (leaf 141304224719037) (leaf 141304224653533))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104664527037) (leaf 139104664395965))) (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))) (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 70927023825007) (leaf 70927023792239)) (.fork (leaf 70927023726687) (leaf 70927023726655)))))
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826438225983)) (.fork (leaf 115457138711704186634616894) (leaf 141304358985967))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 140204578824415)))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140203773386943))) (.fork (.fork (leaf 9445881521099733975230) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841377) (leaf 70927023841345))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 116061638510497148659695712)) (.fork (leaf 116061638510497148122693696) (leaf 116061638510494949099438144)))))
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969569))) (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751857) (leaf 141304224751841)))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 9482770506747171700960))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3318163) (.fork (leaf 3326211) (leaf 3350935))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3211529))) (.fork (.fork (leaf 3227913) (leaf 3260681)) (.fork (leaf 3293449) (.fork (leaf 3178765) (leaf 3195149))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3162383)) (.fork (leaf 3211535) (leaf 3244303))) (.fork (.fork (leaf 3260687) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3408145)))) (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3522833) (leaf 3358995))) (.fork (.fork (leaf 3391763) (leaf 3424531)) (.fork (leaf 3490067) (leaf 3522835)))))
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3277077) (leaf 3162391))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231)))) (.fork (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3473689))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3195163) (.fork (leaf 3244315) (leaf 3277083))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (.fork (leaf 3440927) (leaf 3178785)) (.fork (leaf 3359011) (leaf 3391779))) (.fork (.fork (leaf 3424547) (leaf 3457315)) (.fork (leaf 3178789) (leaf 3195173)))))
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309861) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3522857) (leaf 3162411))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3260715) (.fork (leaf 3309867) (leaf 3326251))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3178801) (leaf 3309873)))) (.fork (.fork (.fork (leaf 3326257) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031)))))
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487))) (.fork (.fork (leaf 3522871) (leaf 3178809)) (.fork (leaf 3227961) (leaf 3277113)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3178813) (.fork (leaf 3195197) (leaf 3244349))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277117) (leaf 3211583)) (.fork (leaf 3277119) (leaf 3309887))) (.fork (.fork (leaf 3326271) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3359043)) (.fork (leaf 3391811) (leaf 3539267)))))
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3227973)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3375433) (leaf 3408201)) (.fork (leaf 3424585) (leaf 3457353))) (.fork (.fork (leaf 3490121) (leaf 3539273)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3375437) (leaf 3391821))) (.fork (.fork (leaf 3440973) (leaf 3457357)) (.fork (leaf 3539277) (leaf 3178833)))) (.fork (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3293521) (leaf 3342673))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749)))))
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215))) (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3211609)) (.fork (leaf 3359067) (leaf 3391835))) (.fork (.fork (leaf 3440987) (leaf 3473755)) (.fork (leaf 3490139) (.fork (leaf 3539291) (leaf 3178845))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195229) (leaf 3342685)) (.fork (leaf 3162463) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297)))))
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195235) (leaf 3309923)) (.fork (leaf 3375461) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3506533) (leaf 3539301)))) (.fork (.fork (.fork (leaf 3359079) (leaf 3408231)) (.fork (leaf 3457383) (leaf 3506535))) (.fork (.fork (leaf 3178857) (leaf 3359083)) (.fork (leaf 3441003) (.fork (leaf 3506539) (leaf 3178861))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195245) (leaf 3162479)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3342703)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313))) (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3424627) (leaf 3506547)))))
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539315) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3539327)) (.fork (leaf 3178881) (leaf 3309953)))) (.fork (.fork (.fork (leaf 3342721) (leaf 7)) (.fork (leaf 135) (leaf 11))) (.fork (.fork (leaf 139) (leaf 1245208)) (.fork (leaf 1277980) (.fork (leaf 1376296) (leaf 1409068))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47) (leaf 175)) (.fork (leaf 1474612) (leaf 1490998))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 1638472) (leaf 1671244)))) (.fork (.fork (.fork (leaf 79) (leaf 207)) (.fork (leaf 1736788) (leaf 1753174))) (.fork (.fork (leaf 1785946) (leaf 1835104)) (.fork (leaf 1867876) (.fork (leaf 2031736) (leaf 2064508))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert033455
namespace Cert033455
open Q7.Orbit033455
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 54, 6, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert033455
namespace Q7.Orbit033455
open Cert033455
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
end Q7.Orbit033455
namespace Q7.Orbit033455
open Cert033455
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
end Q7.Orbit033455
namespace Q7.Orbit033455
open Cert033455
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 54 6 56 = [0, 3, 3, 4, 5, 5] := by decide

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
end Q7.Orbit033455
namespace Cert033455
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [9, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [1, 7, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.upC 5 0 [1, 13, 21] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.pinC 6 0 (by decide)), (m.pinC 6 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 15] (by decide)), (m.upC 7 0 [6, 5, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 3, 15] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 23] (by decide)), (m.upC 7 0 [6, 3, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 15, 23] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩, ⟨(m.upC 7 0 [6, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [9, 0, 40] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩, ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [8, 11, 13] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), ⟨(m.upC 9 1 [8, 11, 25] (by decide)), (m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 42] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [8, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)), (m.upC 10 1 [11, 8, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [10, 3, 27] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [9, 15, 27] (by decide)), ⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 8] (by decide)), (m.upC 12 0 [13, 14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 8, 44] (by decide)), ⟨(m.upC 12 0 [13, 28, 44] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.upC 12 0 [8, 28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 28] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)), (m.upC 12 1 [13, 8, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)), (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 9] (by decide))⟩, ⟨(m.upC 13 0 [12, 15, 5] (by decide)), (m.upC 13 0 [12, 15, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 45] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 5] (by decide)), ⟨(m.upC 13 0 [15, 9, 29] (by decide)), (m.upC 13 0 [15, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [15, 5, 29] (by decide)), (m.upC 13 0 [15, 5, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 29, 45] (by decide)), (m.upC 13 0 [9, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [9, 29, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [15, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.upC 14 1 [15, 12, 6] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 6] (by decide)), (m.upC 14 1 [15, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 13, 11] (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 31, 47] (by decide)), (m.upC 15 0 [13, 11, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 7, 31] (by decide)), ⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 20, 0] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)), (m.upC 16 1 [17, 18, 0] (by decide))⟩, ⟨(m.upC 16 1 [17, 20, 0] (by decide)), ⟨(m.upC 16 1 [17, 24, 0] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)), (m.upC 16 1 [18, 24, 0] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 24, 0] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)), (m.upC 17 0 [16, 19, 49] (by decide))⟩, ⟨(m.upC 17 0 [16, 21, 25] (by decide)), (m.upC 17 0 [16, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [25, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [16, 19, 21] (by decide))⟩, ⟨(m.upC 17 1 [16, 19, 25] (by decide)), (m.upC 17 1 [16, 19, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)), (m.upC 17 1 [16, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [16, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 16, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 16, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 16, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [16, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 51] (by decide)), ⟨(m.upC 19 0 [18, 23, 27] (by decide)), (m.upC 19 0 [18, 23, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [23, 27, 3] (by decide)), (m.upC 19 0 [23, 27, 51] (by decide))⟩, ⟨(m.upC 19 0 [23, 3, 51] (by decide)), (m.upC 19 0 [27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)), (m.upC 19 1 [17, 23, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 27, 3] (by decide)), ⟨(m.upC 19 1 [17, 3, 51] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 16, 28] (by decide))⟩, ⟨(m.upC 20 0 [21, 16, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), ⟨(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)), (m.upC 20 1 [21, 16, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [16, 28, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 29] (by decide)), (m.upC 21 0 [20, 23, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [23, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 5, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.upC 21 0 [17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)), (m.upC 21 1 [20, 23, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 5] (by decide)), (m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [25, 16, 56] (by decide)), ⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)), (m.upC 24 0 [26, 8, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 16, 56] (by decide)), (m.upC 24 0 [28, 8, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 16, 56] (by decide)), (m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 16, 56] (by decide))⟩, ⟨(m.upC 24 1 [26, 8, 56] (by decide)), (m.upC 24 1 [28, 16, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)), (m.upC 25 0 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 9] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 29] (by decide)), ⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 24, 10] (by decide))⟩, ⟨(m.upC 26 0 [27, 30, 10] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [27, 24, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 58] (by decide)), ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 19] (by decide)), (m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), (m.upC 27 0 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 11] (by decide)), (m.upC 27 0 [25, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)), (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 28 0 [29, 24, 12] (by decide)), (m.upC 28 0 [30, 24, 20] (by decide))⟩, ⟨(m.upC 28 0 [30, 24, 12] (by decide)), (m.upC 28 0 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 20, 12] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)), (m.upC 28 1 [29, 30, 24] (by decide))⟩, ⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 60] (by decide)), (m.upC 28 1 [29, 20, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 20, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 25] (by decide)), ⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)), (m.upC 29 0 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 13] (by decide)), (m.upC 29 0 [28, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)), (m.upC 29 0 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [28, 13, 61] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 61] (by decide)), ⟨(m.upC 29 0 [25, 13, 61] (by decide)), (m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 31, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)), (m.upC 29 1 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 61] (by decide)), (m.upC 29 1 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)), (m.upC 29 1 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.upC 29 1 [25, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)), (m.upC 29 1 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [21, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [28, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [26, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 27, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 27, 63] (by decide)), (m.upC 31 0 [29, 23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 23, 63] (by decide)), (m.upC 31 0 [29, 15, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 15] (by decide)), (m.upC 31 0 [27, 23, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [27, 15, 63] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [33, 34, 0] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 36, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))⟩, ⟨(m.upC 32 1 [33, 34, 0] (by decide)), (m.upC 32 1 [33, 36, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [33, 40, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 36, 0] (by decide)), ⟨(m.upC 32 1 [34, 40, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 32 1 [36, 40, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.lowC 32 1 [33, 34, 36, 40, 48] (by decide)), (m.sepC 33 (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [32, 35, 37] (by decide)), (m.upC 33 0 [32, 35, 41] (by decide))⟩, ⟨(m.upC 33 0 [32, 35, 49] (by decide)), (m.upC 33 0 [32, 37, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [32, 37, 49] (by decide)), (m.upC 33 0 [32, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 1] (by decide)), (m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 0 [41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [32, 35, 37] (by decide)), (m.upC 33 1 [32, 35, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [32, 35, 49] (by decide)), (m.upC 33 1 [32, 37, 41] (by decide))⟩, ⟨(m.upC 33 1 [32, 37, 49] (by decide)), (m.upC 33 1 [32, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 32, 42] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 32, 50] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [32, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 32, 42] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 32, 50] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [32, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [39, 43, 51] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 51, 3] (by decide)), (m.upC 35 1 [33, 39, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 51] (by decide)), (m.upC 35 1 [33, 43, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 51, 3] (by decide)), (m.upC 35 1 [39, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [39, 43, 3] (by decide)), ⟨(m.upC 35 1 [39, 51, 3] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.sepC 36 (by decide)), (m.upC 36 0 [37, 32, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [37, 32, 52] (by decide)), (m.upC 36 0 [37, 44, 52] (by decide))⟩, ⟨(m.lowC 36 0 [37, 38, 32, 44, 4] (by decide)), (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.upC 36 1 [37, 32, 44] (by decide))⟩, ⟨(m.upC 36 1 [37, 32, 52] (by decide)), (m.upC 36 1 [37, 44, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 36 1 [32, 44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 53] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [33, 45, 53] (by decide)), (m.upC 37 0 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.upC 37 0 [45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 33] (by decide)), (m.upC 37 1 [36, 39, 45] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)), (m.upC 37 1 [36, 39, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 33, 45] (by decide)), ⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [39, 33, 45] (by decide)), (m.upC 37 1 [39, 33, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [39, 33, 5] (by decide)), (m.upC 37 1 [39, 45, 53] (by decide))⟩, ⟨(m.upC 37 1 [39, 45, 5] (by decide)), (m.upC 37 1 [39, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)), (m.upC 39 1 [37, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.sepC 40 (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)), (m.upC 40 0 [41, 44, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 32, 56] (by decide)), ⟨(m.upC 40 0 [41, 56, 8] (by decide)), (m.upC 40 0 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [42, 32, 56] (by decide)), (m.upC 40 0 [42, 56, 8] (by decide))⟩, ⟨(m.upC 40 0 [44, 32, 56] (by decide)), (m.upC 40 0 [44, 56, 8] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)), (m.upC 40 1 [41, 44, 56] (by decide))⟩, ⟨(m.upC 40 1 [41, 32, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)), (m.upC 40 1 [42, 32, 56] (by decide))⟩, ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 32, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)), (m.upC 41 0 [40, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 45] (by decide)), ⟨(m.upC 41 1 [40, 43, 33] (by decide)), (m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 0 [43, 34, 10] (by decide)), (m.upC 42 0 [43, 58, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 10] (by decide)), (m.upC 42 0 [46, 34, 10] (by decide))⟩, ⟨(m.upC 42 0 [46, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 46] (by decide)), ⟨(m.upC 42 1 [43, 40, 34] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 46, 58] (by decide)), (m.upC 42 1 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 58, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 59] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 47, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 46, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 36, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 36, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.lowC 44 0 [45, 46, 36, 60, 12] (by decide)), (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 0 [46, 40, 36, 60, 12] (by decide)), (m.upC 44 1 [45, 46, 40] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 46, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 12] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 1 [45, 40, 12] (by decide)), (m.upC 44 1 [45, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 40, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)), (m.upC 44 1 [46, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 1 [45, 46, 40, 36, 60] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))⟩, ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 36, 60, 12] (by decide)), (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [46, 40, 36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)), (m.upC 45 0 [44, 47, 13] (by decide))⟩, ⟨(m.upC 45 0 [44, 41, 37] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 37, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), (m.upC 45 1 [44, 47, 41] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [44, 41, 37] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), (m.upC 45 1 [41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.upC 45 1 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [44, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 63] (by decide)), (m.upC 47 0 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 0 [46, 43, 63] (by decide)), (m.upC 47 0 [46, 43, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 0 [46, 63, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)), (m.upC 47 0 [45, 39, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 39, 15] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [43, 39, 63] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩, ⟨(m.upC 47 0 [43, 63, 15] (by decide)), ⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 45, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 43, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 63, 15] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)), (m.upC 47 1 [45, 43, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.sepC 48 (by decide)), ⟨(m.upC 48 0 [49, 50, 56] (by decide)), (m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 56, 32] (by decide)), (m.upC 48 0 [49, 56, 16] (by decide))⟩, ⟨(m.upC 48 0 [50, 56, 32] (by decide)), (m.upC 48 0 [50, 56, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [52, 56, 32] (by decide)), (m.upC 48 0 [52, 56, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)), (m.upC 48 1 [49, 56, 32] (by decide))⟩, ⟨(m.upC 48 1 [49, 56, 16] (by decide)), (m.upC 48 1 [50, 56, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)), (m.upC 48 1 [52, 56, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.upC 49 0 [51, 53, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)), (m.upC 49 0 [51, 33, 17] (by decide))⟩, ⟨(m.upC 49 0 [53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 57, 33] (by decide)), (m.upC 49 1 [51, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [53, 57, 33] (by decide)), (m.upC 49 1 [53, 57, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.upC 49 1 [57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 34] (by decide)), (m.upC 50 0 [51, 54, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [54, 58, 18] (by decide)), (m.upC 50 0 [54, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 0 [51, 48, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 54, 58] (by decide)), ⟨(m.upC 50 1 [51, 54, 34] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [54, 58, 34] (by decide)), (m.upC 50 1 [54, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))⟩, ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 49, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [55, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)), (m.upC 52 0 [53, 54, 20] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 36] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 54, 48] (by decide)), (m.upC 52 1 [53, 54, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)), (m.upC 52 1 [53, 54, 20] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)), (m.upC 52 1 [54, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [54, 36, 20] (by decide)), ⟨(m.lowC 52 1 [53, 48, 60, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)), (m.upC 53 0 [52, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)), (m.upC 53 0 [52, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 49, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 49, 37] (by decide)), (m.upC 53 1 [52, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 61, 37] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [52, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), ⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩, ⟨(m.pinC 54 0 (by decide)), (m.pinC 54 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 52] (by decide)), (m.upC 54 0 [55, 50] (by decide))⟩, ⟨(m.upC 54 0 [55, 62] (by decide)), (m.upC 54 0 [52, 50] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 62] (by decide)), (m.upC 54 0 [50, 62] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 54 1 [55, 52] (by decide)), (m.upC 54 1 [55, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 62] (by decide)), (m.upC 54 1 [52, 50] (by decide))⟩, ⟨(m.upC 54 1 [52, 62] (by decide)), (m.upC 54 1 [50, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 51] (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 63] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 63, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 63, 23] (by decide)), ⟨(m.upC 55 0 [54, 39, 23] (by decide)), (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 23] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩, ⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), (m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩, ⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩, ⟨(m.upC 56 0 [60, 48] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩, ⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩⟩, ⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), (m.upC 56 1 [57, 58] (by decide))⟩, ⟨(m.upC 56 1 [57, 60] (by decide)), ⟨(m.upC 56 1 [57, 48] (by decide)), (m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)), (m.upC 56 1 [58, 60] (by decide))⟩, ⟨(m.upC 56 1 [58, 48] (by decide)), (m.upC 56 1 [58, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 24] (by decide)), (m.upC 56 1 [60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 40] (by decide)), (m.upC 56 1 [60, 24] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)), (m.upC 56 1 [48, 24] (by decide))⟩, ⟨(m.upC 56 1 [40, 24] (by decide)), (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 49] (by decide)), (m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 49, 41] (by decide)), ⟨(m.upC 57 1 [56, 49, 25] (by decide)), (m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 50] (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)), (m.upC 58 0 [56, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 62] (by decide)), (m.upC 58 1 [59, 56, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)), (m.upC 58 1 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 42] (by decide)), (m.upC 58 1 [56, 50, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 63, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [57, 43, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [63, 51, 43] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 63, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.upC 59 1 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.sepC 60 (by decide)), (m.upC 60 0 [61, 62, 56] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)), (m.upC 60 0 [61, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 28] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 52, 28] (by decide)), (m.upC 60 0 [56, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)), (m.upC 60 1 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 44] (by decide)), ⟨(m.upC 60 1 [61, 56, 28] (by decide)), (m.upC 60 1 [61, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 52, 44] (by decide)), (m.upC 60 1 [56, 52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)), (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 63, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.upC 61 0 [60, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 57, 53] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [63, 53, 29] (by decide)), (m.upC 61 0 [63, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 63, 45] (by decide)), (m.upC 61 1 [60, 63, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 45] (by decide)), ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), (m.upC 61 1 [63, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 29] (by decide)), (m.upC 61 1 [57, 45, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩, ⟨(m.upC 62 0 [63, 54, 46] (by decide)), (m.upC 62 0 [63, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [60, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 59] (by decide)), ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 0 3 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 11 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨⟨(m.bitC 3 2 (by decide)), (m.bitC 3 3 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 6 0 (by decide))⟩, ⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩⟩, ⟨⟨(m.bitC 6 3 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), (m.bitC 7 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 2 (by decide)), (m.bitC 7 3 (by decide))⟩, ⟨(m.bitC 7 5 (by decide)), (m.bitC 8 0 (by decide))⟩⟩, ⟨⟨(m.bitC 8 1 (by decide)), (m.bitC 8 2 (by decide))⟩, ⟨(m.bitC 8 4 (by decide)), (m.bitC 8 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩, ⟨(m.bitC 9 3 (by decide)), (m.bitC 10 0 (by decide))⟩⟩, ⟨⟨(m.bitC 10 1 (by decide)), (m.bitC 10 2 (by decide))⟩, ⟨(m.bitC 10 3 (by decide)), (m.bitC 10 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩, ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩, ⟨⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩, ⟨(m.bitC 12 1 (by decide)), ⟨(m.bitC 12 2 (by decide)), (m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 13 0 (by decide)), (m.bitC 13 1 (by decide))⟩, ⟨(m.bitC 13 2 (by decide)), (m.bitC 13 3 (by decide))⟩⟩, ⟨⟨(m.bitC 13 4 (by decide)), (m.bitC 13 5 (by decide))⟩, ⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 2 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 16 0 (by decide)), (m.bitC 16 1 (by decide))⟩⟩, ⟨⟨(m.bitC 16 2 (by decide)), (m.bitC 16 3 (by decide))⟩, ⟨(m.bitC 17 0 (by decide)), (m.bitC 17 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 4 (by decide)), (m.bitC 18 1 (by decide))⟩, ⟨(m.bitC 18 2 (by decide)), (m.bitC 18 4 (by decide))⟩⟩, ⟨⟨(m.bitC 18 5 (by decide)), (m.bitC 19 0 (by decide))⟩, ⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩, ⟨(m.bitC 19 5 (by decide)), (m.bitC 20 0 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 (by decide)), (m.bitC 20 2 (by decide))⟩, ⟨(m.bitC 20 3 (by decide)), ⟨(m.bitC 20 4 (by decide)), (m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 21 0 (by decide)), (m.bitC 21 1 (by decide))⟩, ⟨(m.bitC 21 2 (by decide)), (m.bitC 21 3 (by decide))⟩⟩, ⟨⟨(m.bitC 21 4 (by decide)), (m.bitC 21 5 (by decide))⟩, ⟨(m.bitC 23 0 (by decide)), (m.bitC 23 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 23 5 (by decide)), (m.bitC 25 0 (by decide))⟩, ⟨(m.bitC 25 1 (by decide)), (m.bitC 25 2 (by decide))⟩⟩, ⟨⟨(m.bitC 25 3 (by decide)), (m.bitC 25 4 (by decide))⟩, ⟨(m.bitC 25 5 (by decide)), (m.bitC 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 1 (by decide)), (m.bitC 26 2 (by decide))⟩, ⟨(m.bitC 26 3 (by decide)), (m.bitC 26 4 (by decide))⟩⟩, ⟨⟨(m.bitC 26 5 (by decide)), (m.bitC 27 0 (by decide))⟩, ⟨(m.bitC 27 2 (by decide)), (m.bitC 27 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 28 0 (by decide)), (m.bitC 28 1 (by decide))⟩, ⟨(m.bitC 28 2 (by decide)), (m.bitC 28 3 (by decide))⟩⟩, ⟨⟨(m.bitC 28 4 (by decide)), (m.bitC 28 5 (by decide))⟩, ⟨(m.bitC 29 0 (by decide)), ⟨(m.bitC 29 1 (by decide)), (m.bitC 29 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 29 3 (by decide)), (m.bitC 30 1 (by decide))⟩, ⟨(m.bitC 30 3 (by decide)), (m.bitC 30 4 (by decide))⟩⟩, ⟨⟨(m.bitC 30 5 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.bitC 31 0 (by decide)), (m.bitC 31 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 2 (by decide)), (m.bitC 31 3 (by decide))⟩, ⟨(m.bitC 31 4 (by decide)), (m.bitC 31 5 (by decide))⟩⟩, ⟨⟨(m.conC 11 (by decide)), (m.bitC 32 0 (by decide))⟩, ⟨(m.bitC 32 1 (by decide)), (m.bitC 32 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 0 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 34 0 (by decide)), (m.bitC 34 1 (by decide))⟩⟩, ⟨⟨(m.bitC 34 2 (by decide)), (m.bitC 34 3 (by decide))⟩, ⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 (by decide)), (m.bitC 35 1 (by decide))⟩, ⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩⟩, ⟨⟨(m.bitC 35 4 (by decide)), (m.bitC 35 5 (by decide))⟩, ⟨(m.bitC 36 0 (by decide)), ⟨(m.bitC 36 1 (by decide)), (m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 0 (by decide)), (m.bitC 37 1 (by decide))⟩⟩, ⟨⟨(m.bitC 37 2 (by decide)), (m.bitC 37 3 (by decide))⟩, ⟨(m.bitC 37 5 (by decide)), (m.bitC 39 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩, ⟨(m.bitC 39 4 (by decide)), (m.bitC 39 5 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 43 1 (by decide))⟩, ⟨(m.bitC 44 0 (by decide)), (m.bitC 44 1 (by decide))⟩⟩, ⟨⟨(m.bitC 44 2 (by decide)), (m.bitC 44 3 (by decide))⟩, ⟨(m.bitC 44 4 (by decide)), ⟨(m.bitC 44 5 (by decide)), (m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 45 1 (by decide)), (m.bitC 45 5 (by decide))⟩, ⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩⟩, ⟨⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩, ⟨(m.bitC 46 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 46 5 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩, ⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 4 (by decide))⟩, ⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩⟩, ⟨⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩, ⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩, ⟨(m.bitC 50 3 (by decide)), (m.bitC 50 4 (by decide))⟩⟩, ⟨⟨(m.bitC 51 0 (by decide)), (m.bitC 52 0 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), ⟨(m.bitC 52 4 (by decide)), (m.bitC 53 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 53 1 (by decide)), (m.bitC 54 0 (by decide))⟩, ⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩⟩, ⟨⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 2 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩⟩, ⟨⟨(m.bitC 56 0 (by decide)), (m.bitC 56 1 (by decide))⟩, ⟨(m.bitC 56 2 (by decide)), (m.bitC 56 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 56 5 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩⟩, ⟨⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.conC 1 (by decide)), (m.bitC 61 0 (by decide))⟩⟩, ⟨⟨(m.bitC 61 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 61 2 (by decide)), ⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩⟩, ⟨⟨(m.bitC 62 2 (by decide)), (m.bitC 62 5 (by decide))⟩, ⟨(m.bitC 63 0 (by decide)), (m.bitC 63 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 63 5 (by decide)), (m.unitC 2 0 (by decide))⟩, ⟨(m.unitC 2 1 (by decide)), (m.unitC 4 0 (by decide))⟩⟩, ⟨⟨(m.unitC 4 1 (by decide)), (m.unitC 11 0 (by decide))⟩, ⟨(m.unitC 13 0 (by decide)), ⟨(m.unitC 19 0 (by decide)), (m.unitC 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 22 0 (by decide)), (m.unitC 22 1 (by decide))⟩, ⟨(m.unitC 25 0 (by decide)), (m.unitC 26 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 35 0 (by decide)), (m.unitC 37 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 38 0 (by decide)), (m.unitC 38 1 (by decide))⟩, ⟨(m.unitC 41 0 (by decide)), (m.unitC 42 0 (by decide))⟩⟩, ⟨⟨(m.unitC 44 0 (by decide)), (m.unitC 47 0 (by decide))⟩, ⟨(m.unitC 49 0 (by decide)), ⟨(m.unitC 59 0 (by decide)), (m.unitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert033455
namespace Q7.Orbit033455
open Cert033455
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 54, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit033455
namespace Packed033455
open Replay
def s0 := Cert033455.trie
theorem start {f : Nat → Bool} (c : Cert033455.Roots f) : Good f s0 := init c
end Packed033455
namespace Packed033455
open Replay
def a0 : List Nat := [5100441600,9395408897,17985343490,43759800324,52349734917,28589718409223,46181904453640,81366276542473,151735020720138,81367350284299,151736094461964,151738241945613,151742536912910,310099059052559,433244361363472,327692318838801,362878838411282,433247582588947,8322060308,42685992982,37386885304344,72572331266073,107756703354906,72572331135003,107756703223836,178125447401501,178129742630943,318896225947680,354081671909409,389266043998242,459634788175907,389266043867172,459634788044837,389270339096614,459639083274279,459643378241576,50583172649001,332092513292330,340888606314539,393665164447788,464033908625453,340889143185454,464035519238191,72576089821232,72576089690161,138547324489778,208916068667443,68176969437236,138546787487797,208915531665462,138546787356727,208915531534392,208924121731129,354085430464570,354085430333499,420056665133116,490425409310781,349686310080574,420056128131135,490424872308800,420056128000065,490424872177730,490433462374467,94568470122564,367281180872773,376077273894982,376077810765895,499224186818632,156149175390281,164945805283402,217722363416651,437658516033612,446454609055821,464046795100238,499231167189071,446455145926736,464047331971153,499231704059986,464048405712979,499232777801812,28725973077,34094682198,68458745944,68458614873,283704336617563,248517816258652,248511372759133,565213677391966,530028229595231,565213677260896,530027156901985,530027155853410,565213676474467,565213675425892,31947657317,33021399142,31409672295,31408623720,33021464681,31946543210,31945494635,33020285036,33019236461,26577834094,22281818223,3664450022650534889795930886256,66311590001,67385331826,65773604980,65772556405,67385397366,66311000183,66310475896,66309427321,67384742010,67384217723,67383169148,60941766781,60940718206,56645750911,302267762492004626020765824,266113223659649,266113222611074,257308539654275,556419732115588,547622564827269,547622564302982,547622563254407,556418657849480,556418657325193,556418656276618,538822175264907,538817880297612,279308438048909,266113761120398,266113760596111,266113759547536,261707123101841,560817778692242,547623101763731,547623101239444,547623100190869,560817240772758,560817239724183,543220759761048,543220758712473,543216463745178,279308972953755,270508586012828,270508584964253,270504289996958,560818852565151,556420268658848,556420268134561,556420267085986,560818314645667,552017925607588,552013630640293,283708094386342,279301456892071,565217435816104,565217435029673,565217433981098,560818314776747,560818313728172,560817241034925,560817239986350,560810797535407,297428516916237805762154675,3723878398533872686337485443253,2505892906980683546664807862454,25962752060549764298616001279201463,4864100920265314493,3723878398533530390769667051711,2466273990020038690388198068416,2466273990019768437023133438145,2466273990019768175309298045126,3169281252668908119269103407304,34831632655246777520330,20852545625784340100362611724095699,1742457076272376373774558372815879083135191,36455018197933184127193,37045314008291889778907,3169281252668872081673844396253,101209379039,310730683789144476093419746,75976118500,1377629194593381477495362351061946654855404,112483799277,82955899118,112484323567,111413072112,101210034417,101210689779,112486027508,101210296565,3060334074553449714211733901558,309521760131528172886528247,2466248599036051936418873250041,2535534550739270582694312939771,110874038524,2535534550886808491091391189246,2535534550886916610473971421439,116241764608,3458898668467163394,309521760131528172617109764,2505891698054791865644159373573,658865096222756303902982649870322852565254,24339961183164980744262579382522120,38075268793209763008778,3495149591802810636,319162319768746440194658573,319167042423459685991584014,319167042423477280056840463,24795162540335207420176,29517529023204852633873,324003335781555780356018450,30108185121534821667091,593744332591383,42417525019,336089347386791491111817500,336094069753274360757031197,336094070185633119124132126,26861305980577678692639,31584104822205691007264,340925640961069163683057953,340930363831959589640278306,27451601799733551108387,32173968282603196322084,32174472690159508328741,43388579617984232886567,43388579648770558464297,3278990009466687787,4143681137921823021,4143711924516000047,4143711924247400753,43978947525520468807987,3351056400671379765,4215747529126514999,4215778315720823097,367529978598566580353241402,35421207775309452284219,35420937548335619248444,35421207775309451497789,120960507810110,129756600832319,116561923903808,116561923379521,129757137703234,129756062912835,402469848453444,411265941475653,398071264547142,398071264022855,411266478346568,402469311058249,402469310533962,411265404080459,411265403556172,384457006108538435426783565,384457006108538434353041742,384457006090513040727281999,37487243142355005411664,37487243142353931669841,37487225116960305910098,48110946171231213261140,3855521139105272150,4143751515256983896,4143782301582561626,48701314078767449182556,3927587530309964126,4215817906461675872,4215848693055983970,4215848692787253604,406215605132538870822867301,406215605402765843581374822,35421514079465256784231,35421784306439089033576,191337842970985,200133935993194,186939259064683,186939257491820,200134472864109,472847183614318,481643276636527,481643813507440,472846646219121,472846644646258,481642739241331,481642737668468,423142632912737698654916981,423142632912737697581175158,423142632894712303955415415,37487819673484644782456,37487819673484642947449,37487819673483569205626,37487801648089943445883,235322064605564,508035851194749,516831944216958,503637266764159,503637265715584,508035313275265,516831406297474,230925093015939,230925091967364,226518455521669,512434434576774,512434433659271,512434432610696,508035313406345,508035312357770,543220759237003,543220758188428,508027796165005,239722260697486,239722258862479,521231600554384,521231599505809,516831405511058,54014336708352823988628,4576185049811194262,4630256802035929496,37931063654105624646042,2228558066273847025726026191260,11330085402675036934921730779027635202121011616,393640733708706,111947714979,115168154020,494823455625638,115169989031,3733767406867821438183016108457,305895130336728668459372971,101211345324,27585225972093525728077428048925101,696978715322273208261364538733333513376179,2228553228356382731848357974456,72754696634,87048562510824029707964860,4576185048468918718,261159709220025824889737663,309521760131556759919956418,110875218371,3179141250915274771734955692487,673539246387788050763677271135805627056361612331323869,13660998882993796992931213604715920173071390948136929418269011896070572816807420367339,111409926636,1882545099890848527099089626502937240528722641949187282826873514510251974929814015]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6537088329994035050743826094770311247547014734634060612521030630009777519393717917894826261566206548298929510158383058451975728462951646337154396838162852093763548009041114446891672187070843390750988073342870163433707065250158535362565911506145371943276253265167886705073355098982061913878237753188101374955688448517678545040614673433558681081594904811590427018459959018808951395981287275947475163122103736282744842485384972742928153198998108729955736025228538560456046546814347069915877650029165421525441346795669773263792634286103828549057500028199522173236405264562241354468263275799408382785103855031185478150089768279213204349461799445141574526749237371026888224778696082346097637690475314880337768768692193551797051909479705076429620695747694790814264122075549256292002598873436867742218850607546785117393981846813570131756909565343318157448436256736930643080670657234782116886888407943605303026507404014039145165924909759440857935587722770599196788196937883086741804308770753568170955953238230041617446771549776001215656073099144225573455311970028368138128157761502480929492073247285685169681244689293644934245716856308980843579189368183298270172129524946844306768253704830141074716799190296270201583285828871875381816234509763895432181924209351917857782090867839538558574983780587585281822459555670536413761567833201789364909685270860954833744515506350755544700539966610616912354772219228391881031056671732874371567753188676237862411977349108902979830113119915949005718828804736479494564718659737400884427568342209779345276732705041983310352939869948624645311976540258088388801132276096722125124604067796647213348170025220205045013238769181823644640022168711189784906716602629414896644566268987602747473212449796615530698543110894790895369156045120497720482716463206651490058540034072786696594115243958582251339397875800667257290952147320080408274217739019614343543394323019436820441178729532311954245722868989424182074322899007131013216402591919503430743131780627302079884786345435628621208771246057244737691601365531924752995154758023267618710772367636056519742687722727207882532120259852255396680712830929721358247728894019760838681017448260711728468373893185801712578094093149538829598102114000058084783629124713172464765057198058949277834175128348355083580759864975011557313977913985625900816929677127904617758475174719597868715522635610756268146197941222617278200719802949475515668740670996831867610560980065798771676539425770998562095158723203638856786881151694748894259313386258032504376719120487810383365365768329661430915221579442542390260113806511224597941228359766195762998113429303839604574653312882530164376299650392432950309362920370777054631273945376034836648087721149134325211737807086795996707637253242230883073775146650211556999367286255028940863804072310246887800197577058444036506540885298403324325818805006382351453995893188285453892515901859428345420748156339672410424161701343421903297704138593792588015327890509119709171625211991165903527382132386363000204341826667489505278854018388617446311596825733584393050975790390544692050944934033961522578190363746653736761937893402536636199356018855228182848464283686261603381742329953342946315799673295970930786825604074226006082798542196894039068733171453565936128917546069257126358208932511344591956885126718469648259177274153379309008510945993847077226507313970493242505200994721405145141139185887301646101276207644454759630006184592802895319911794770125367543322889320953759316344188586776378680497711954442128432194074578739639845841359464485678923113668326748239289864104021174263571819922388491513419550005251570961801507616970301683479419030548779893205287542392546281441140902989201734085711524324632256238679195894810297300509073402999868343472770257106434864745830439267420514376085597245423060676358080677254257227432959275004413928697746117604425290050482055895735437974762652785953640430990672657225103584961811196453101124990300277900768023008362752271448774005486585575169560016734483398077489934382700839532530237662701236305516283219533434218736257471107007169983046128826048351406669585483941439749970842844686943910349326801036703314385664292791713240342470535124225919640876313484818756666243522621973949876489158658)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4197858474402779709,272035318491314928902378160,921984298817056431767585674413300051604618612767855291,128950532044904612465469050751841079997,494832045822655,259947093583189105867461313,1176142816282026814496315390481707389457092,3733733552221550857218265715398,91545703111,3377206820907361338047317938888,57555030535047049515721,301050571432061097470530251,85639795405,37488270057640664666831,110875087568,3377243094290768918002879107794,24989077512599129068293976579412692,24989592563355908034772119896625878,297423793883118828311483095,26936109645076343599570751629202136,18256347681333354156123599628341979,2466273990020200852962547634909,3119751561396466806824578519776,3624840776210985176626827203297,93157429987,208698694055417311694596511597906006757,2505885650621626425152468882151,2505885650621626425152201528041,921974066655127639877143676481952388300695579615204074,25151356602514042871755059865260779,261159709220025824889836268,4053699314454565613,2515789173149879217919099015918,36159041524856930374384,111411499761,3377226168443706451678214755059,631633200001292682669240756984256817009396,2515789173149879211313169830645,556420262859510,91546620664,2535528505667450616566849016572,3060328026086924428792954491645,85080409565397538043753073525094224639,85080409446555293977154618759897027329,261159709057889641234731779,2505817944724601536178019242757,921984298817056431767585674419344680702691758641386246,10385792168768809210337252948448008,27585225979347966233626728443548425,4053730104536011530,272040188684022335027122962,3050424501787622185336264332052,2535573241236033247208534971159,116242682648,924977453947411615814287930881938495191348275917230885,307102580146619017830109990,37487999839462923473704,3109936301521524854325854933801,297428516826132819005346602,110336316203,25962752021863695313052498299491116,3377240670830688905012785582893,631622565933907760608991022519300987163438,91545834287,23041718623193778838602269887959859,2337513715282784948292176712502,27585225979347966233626715557073719,4161763684406006585,2436546502197433642309350855482,205376111140952778430257856206034572098,23041728543638316726492927288283971,2505892907718823560785137898308,3060328025496574568637892531013,2476107384224474260748643504967,494823455757129,85080409565397537748298897181458961227,20284638161718386992835151904281421,309518217924318261964444494,262366567977252559801717584,113022505809,631625224633317956246089641809192365200211,1181593977776751288067410575130000408056666,111411237723,86177911644,1862067359203169038785825379171,28042438110221288936293,601694751844091182329732271051433319848699963189629808,3458898666319680369,2139393735511185351965554250616,9817646994826985257848702226797435,568766754356576471148506304424700028402001447603540864,2416720111819003251632562541443,20122269834927567764701583206126469,17525992727605507268981999009829809,2505859053515779315517155513267,4053730089503626164,22198550764387377133442449147687977576001420272007716082421480164879111134,111412286431,880099515404393430279798693559727197293795986549411676089754737557827239897448604277284410367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 27271393199117215411526009720574362507002236340178155494099796158625286875569908585993952092172110072487834672484307535988846561825774066281861468311178506955382198793378372050011005056192148788169522349645061676686756863766895161678880568903277947510979985148919422314538654628148777593574357045542901288053537915319219487869904838579694312723890771902865352876636837168846689845740312305536894928501343333514534355881871578715029934629728737812018673434942070991985755510263210108670132767645872418573454959462875551304569295934234244658190700820015290432151631576434375255394998335435357311819795270442493008217013665872088687612751097329780270617254716123552644328428410226979281009747608103110095452047736700437975171886381626287391160485651029637287420983138144899234354932391271619400757700507016215284904303180881467212361917235345090947436931174211840270916653686038566175955214624580385195097720259130764986424936347894028944580488073585115426414867677154482194739788279315520527891128423616688644586886674957557530347171635463934215740558393062628709759693441287726379261492498845208194357509520078990730305056243598685867779749011067713183915273760669034987171414448584152314060523464920555250652906386855039215577047275181605491847404196368508060565858642499579557261205860061179139461868060662648422456282510632598111949242827262300361069762372397357872228518835622021899664175010745033465095497991106358046359802197124072409060035343624055708649233841763066604167863377147666879259352258070672755312311204856152643415468788614138654444135139004496732705175880304324577007938742247155729055438166686933376658599098427909653060720503962287967635928906732866693733612650946182168431200184590069488143296875873810239758022806272324006857807006554164186222424029325640152999182236666784186735693341465330063462464912313638205559232420015406547077068380367934124712874273939788976532249195293413718963902735387132861484759330497825507102857960373174369717416880305049880850491619711002698257299743848888581133639812472931822952796653533972504623860410381946554304940012466498200323591428954347123132030722131525530148196107996278828152490952818421409162125807242130795382925515656804854968819876804329259960748328031284118135124084240678403336165986985501966013965378743980267146280708983810729019728315152745518198051300963655714140045567691362852820185503339647461993469753808415104772576512702321805142857317101127720836564882569263807901857229818619214526475134619582699227465330876483699465571718291206903920959434021040388959343547167408386542631494031461264000539027246296471387137353830134746175868759406030156562812447056049158480645941105195959260420000976054923453410167970507200440144801683585421486276454226034006976186810763561532628756128696710929726199276811791986757787495360218807508743927040153167054232187898131519796867822335270509429308010273985543689078762165926940648711368692993739624316388550303511773047823017313474297752623659855619807697254063483798549207277496811614013894045854412299264260723947023871839991050213247805822939521697678365356528989022734393204)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [12203782333561069836362111599605304843694317972062297383941422063862673969677318099998,4929056458476766007628310325896444557747328313849681679401,1489719524244341577064339523480968496049051688924369829526028991848873753162945611,110874170466,3945498561837077627,85080409288097760022554100975417300141,1181593977776771115660959260818345474790579,8386098401908536608188409323573390976559486146,309513052259448690256647363,3367464096582479085387159049424,3367337155239384912206964069585,225986366405764229705332955486259647701,1881896160496488186509356078363,309517775202462680950510876,4630195248981480737,4053699314451879203,18256367485953916500659467195421990,3377211657200935615718815569191,64474616915991933141948237692260455723,17525992734859062564842389647299892,4630248025539614007,310722419647720279714207033,3060299007143878265344639767866,12203782342609867041707610117070358921326313924937713385582138942973799400823908079080,450240099210759667370958740549690564799674658419555756653906932726912546892917534606551242718888260408813,224371138470349200471121314890684321829552383287722143164371250943514703894015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 167075105249797613524089459678848284116745200776301850171942158896819772019529319116791859270689317293108308392777053773693365831628312217522940507323300317391091074202116687274610765870838582765088091778585196023604715918783002991864526529044170930981585572013037489855390193536173890691023321770986576946613514673019309171846248628414537396381268325944160588774933671145627723221475978407767029594416865936268760239911043213089802326837110401568517529006596274246026284612815842999029841013189434145600858371359546887978492468681784250408596689040154487989564728319909981625610829189614709669840090676205471034504298385406768038377457229713096520623235026013506721024880979713550042818011491771375893697826618686943946934594267981486505811316620388573434862224014775563412330668945953500912085998106535740484845695032305971080316576992387146540553441139973641104390173976647835790095071045890928762957766689476408791151094765685999768618234419373805776265420322270724405579217977782882214216372908731688720257733431612601498058320049536374257272405186444256234751266543304824660858678353814292810690706163787790450318802398805224162464291812313169210580306149622239276691604778953817616803543678642217105569118682366965160765421160552494276685419569177540508763967673907686391937348706754646782887917088130668338174512000486555659950122056609566194653175351758770573655878954624007693017186317350753488098873325164943241536661317535442276900505028137236955062592096556420049477937425160891017699085611710181813652120737064029978637545704792882453372859499089866162420739535038397039838380112388339933449081009412567389572982919366297675080230179954687401808503245816791389113849965859505941964593316548154914143360754087890462630090291064557534125116463121252580399189417644427875336039192800245469726439975832105031917719915337128958915907717852413246607351282015491777535668992214735351882558602192146852962703578268686896021423111523273769401116723348123264874610099269119107883109414275935071255244624921824086573057246823400067908805785053917951600269861244725352459876754860303305850702442210129827634177766340207892719117652148838973073316815460024455319606909776333097766011241670230918470640561575359220753334765387648210729937511799404199297159870258785063044384095457638930392783844120934072129872400241461808621941364984950241486236239547007124829507239537772453755180343075889409692713143959491423557948880138339339195540046481687866295168749217728660366008693708817535731414114871617389500759899721871808768341832455745196226457162867257447088986517543787365598574692377587187383689985509764166407945078963077345394515744124208634705549204592672136398300575911082355152861947581778688910340291222638556872896463765761777815399303434095133884680673080736634905236183055418042697568106707174683146867333387143729311518881314321056407009)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [124959521148063292546185887286753924775,3050424500459384547833505519272,1181593980373573177269115593732552158484149,3367460469805146348886271071927,168166327684077041252817540854353401533,4017560535131854529,124239058379833143089262862246428638305483884205833,2060354702238056807345307258015518716644606666832130911904875635867982097184757567,41525489723387704187843066222683368183463588259334511260909281117995308864,2810380322126337857,528174730519450320312138233037765252355908,2139417918749313500310255081293,372358007887384040822150991,18256308046692092958116259174455121,696978715322273213097510593092814769887059,85080409585215458709241513236511725398,302259202175828143478118232,80427868003064573115442602205338277721,15416493379432656707008418112509798,15254164753783465362339109786261354,305886274800611405442389867,243021246106349826525370222,1489719525900787658594634480663449808529415085429274978846728676302584117243189169,330784183602265269317951061905143968782127074943635043492265367551]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6127641951715497256960143090309187233442941709431817899995309797843855030381716642831632817117189997404330578466688064070209395333905362612801313285289739458203835890548026337222968773742272233909399137666924954044112687598438255970374707774309353150652039284971169473526423619442168989047751255762972437607249515094607650260423255644269013328817824383658219561311425127152429689791386096916074865859454337116264531975008218167763559074575279080730205167116850751519403257873235612535015529937168119259104057395919972863844394408549397112034426591075567392852571624658972955612254967522612145124361729458722160652040269411011247734654069465973287368895044075643084089194705503751486872560414953227322653067151319036242352403375366550551635938725512005178135343472628883107302852008162214498559094772529898824741208442233473655601362597660525174393871810970038289962223279390507592787576589103657063549238284559271376602064729909326678680396565653101306519474532010405127552352206830917053164186857336298175427851087017107590217159872578257369627506838977061805938048981998993815840974296143423798598100537115966298476247718274060565190957564422984083338012698972066026313676463828451099252604779438993728066802366728460858642172768784766051569301004854659102616161612026286161561613773937750566561764352746526475000886646527706010057449536268888484971499208046091558791699002502037468336617441847494537860626375874632995803918446834419294027697889890534169702361127397124622452757665050282607233293044417366850808713311171163561617374594738891558963181233396611904955257332528723682076349946376279119210982906905667502773142636508808230979700884420869358432766534659798408673007763727942568128906661071100076752141256589962083841561214926945726121486106735386204268478579870901493539860255182599100378305844528793570176931462352252781088040910987993305566588493485483752189976527222716628367246639064045346179238200007717820031599980032803989624384815353592217880201857238845889102742889675365762850005804721853579877968908008201746119905057786765197883769803966096154063502751849504152839403527715520749957418971514150498140124627061764682405249509802773819180731535664080509176298235502753849377606817002449692346155519924586720765141432543410042476680765878245314506675041362948035202150380321500033442171907876740282010826248354420620500457594402189495987714563299291601181343561485817395231934360870637237679032942770009039904386156391953400597738956583394716923953601407542732545946776202393992661798046034683446143709947417027943750336609184064313592212151271350652718789436833434264642052563478773926037615068398138835730780368115176655591581941235603038365912277377953195215236189586958744162970164777897213881752478505113766167707272875733550665509297311885822756)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1687985307649861127426185258592231353817144,309512757039468324679850041,116242749565,528174730925098512385171641516710278076542,4929068430732625190756482021146114873181750719454386493715,330778357667190173694561649275166137467414269233843605403695847739,4583561212320032778556678674228726171456587822957019254573226678425929,27748564899480122982871284213553485,10385792183275919045712803044923726,249905248999749882155722817559748450639,220668398687478279128062454853135636817,13114200877366641892049211405106829950065380376324122326600522022900341911608357165434,4053725707564358011,1125551385754123657094606488380885407597321533097548167,10201415859687953944376747136013281606034132127980070410635,48111000214426741709196,2047355393377533741295821723348034494667149,65487654360012330315920279121582181120007444939276325380299171,3882689807500821502728012480995223394638731865008702030481443260766647,5025618535693322918149745897021101894709732225920205714697697215648297136703620032956034415134695174479210836070798199702606804782258034857691551793091988068863]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6103861374342793259430227423038088411025503935431885419691411717105581167351877069100689945599951472379963475061131184562719161397101345860149344463527661305782857240926300509629485244766960605730118245097357726585509662543931538722467077546648273582053520520637423977579535507020917824280450007787280489064482629695312412818873521406193324200496765807606181742197166843100990541331813184580913352627301909444184330922341201151946325547286046620119350747488632798927013639400709827109111116225752988572767005824731035817703554667346976909040558810596895887415400225670145870279042986077819836141335154627965761247069061310420638345796614569332079111429256812003842816545720431040865233889903029765656161605879349564611946829812874882171842570853970418067998849740045772174069817626438760862811244109906032314103964769771624557424052290755477945962827970492124289043548376040311099145610398634306142014389054756198180702436819518837070094837838126751408735802223411368356320338385088462613304301585827935943394215635702857745616824864367765311046967278796606872011539868164732376875758993759574466228339012076719369262642531949696614739373220883406839095802560929456951874646445077434857564238389673179103538940559267975284733220032458966940908658938745572852000840452708474607010825691960048432156124774365492567277968445060326723876343918067700064484477866408139504963039178009997133642384819700614073472700571168583058321826856982739676056683985558019162825471817014046556638931325532558419538472674802314422045486871173328552783397744869166133907765267267334023530198233138428302077476380620458720196669814535634601125637831383036521501315442465066708205321865132764736899670012699775799353418636440604941146873090707266944422927322568755479473673038562712884139765053980153547362085842129215258892776215524148158671388532521350826228594466870151677619984266759930322744955820954568012677262831519644430540923406816189085294614902471311446143526017706474157490898391462245177348223879269884995832724080522711706030914997837660595361540370027881449115431743526098601704264269108565583001790895094370333494716081379164636009941866164621498304368983740345301394837748327608023610814007903523435083380885504755234207652820165798946793781019690640193079808375297410226413840793493561256150820374070860135342591988072507069192542557635979682008288248773124964484295843521968144342325019215130066744619119003594683204779039304425213985973959512663289581677740528888788240795311690260511327555412403370828205005948187128524883521573818484712053310672586161102241726570313101037986628877996568769057432235904941618178888237052293283862382702543722725090960435658016259676882817074417792970623368442889397289707203503666505213604494398838343154904997231933084033957387973)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [64474616915991932552030775886037523082,1267796893092868020350610971275,22879518789250362535471986112010892,92083559054,64474616915991932552066811280126253743,1731562723456584697078994972912877554047754,305890997743625403919833886,27747505070471215452768294591470368,73448843221852558632125658589659306311743292218222,143573987109859426045422714321969093488,2060180081139792081243101993855,6106135773694549688840987648825162039308446092828563086217,673538884848700390495872426960267365342807285079612315,4929068428540194187208505671903114894553353884469167299574,57370764104560345740628196323042786287073874287615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6667652647554333924202200638169140508755501350127217512937933218854218171562590378963709027576262027301379641299354336744117626036110326773470231631874217003803789593831977315779857779103120256237810980240808472795008012187704356028628470898559230265802571704621461668533819638710056144425779066825330772460156369949461068951005792063645060718289434796614898562279224029484579519038076813190978687759382716640138121642863368074071298924131705081423896477368573942912981801458876762792262571329222863546544663791233391915323888665094168660130012962495937740602594282507955086383674908783793617024581569345255847687457747575404010379181260783036584275652980356728891219840190203041155939043874346485758701638076102836597959859619850684102400283153887643118351447204878061943615620064193323588967726042775613418833546118808102134174978173881052730149761816998987024692378181523995838836546899551595610442771864153752915215626695381390186499039454533386314099261446614724044288296527083930217400575330485488482806582985462966261159521069111594426780985683522946134998550618911386592141417171441145871419456759029919431729519945478231558835234360371048542830664975833792154574071705858972456793231918872754254731893511363739763795462660567044420720839347204668427609114030744180963426420961412215101643998523295915676731040935880161444595435639498420430608183330469644922255596204850784631671420309310658408607767523939216950419845667402793578391121336744327410264217515231212454433941344485102949273801527302470460433880032232221446582118113240333689747040598209905717148411155594497837831357430066873699149877671858287529481106344614866698723100913810951164831717004727380115694402754911871090353418064083304137298941456666288140140235713380451131748352615480893910236611287837379257895634167398007960702581268872936179352435709910983482353478052264264260551944329230483152639848999627131337481228783432830972230226851710426430336142979179945426723132886092788948009147795052678137959539615455043634473338967406368608266564593779618544758695226964745618385750447409191681284647509990933269408188377357350743972971343245958512054409455666846947895951332142238699755423116152201757460095944751976098979991292893479971027330083034408579538512120202558406510753810189979366722429857190567494948420211583849560550011954916423549354235414590939906781023760686822171593737637898321870165758519248933477997935813626283399760654446903295934117682469943945860280315516102888125725538946521432149361288931067568658536713397342546640990674672544128963321427324929830104751137503803775134662842405881713228893986508277307349179781433343681419591898127890700427856102473068819674326899822796438720752810949066469719133348324257193398929316517968272955407632598918945578100086677602625919997)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [57370764104566327266609228444470853418845135838208,123321060204446070283443213,6277679483068643351085463163985907010498082478203045813286,355465948444087211966949879130752605265571693555887036734927936571,82219102154382371886703177114598433774484549409852,93546141338791507776546418660038776874257357904995,2466273987216133617575040687214,2466248598445702049876606229615,103893998912,77586734401,116061749163933394472017219,116066324010511268015775058,73448843189182790923245335696684045986487951596957,2466273990020038690373431860640,37929965000122960911777,301054261105141609619660199,19797909810141526389302718406827433,696978715159736629234064565714914112052651,696978715159825760916893113094706848996780,305894982708713084797328814,43191388903125542233251255214047154268891634892562859152416199,2139420335421424096917827362249,27585275527174011304745961651838411,3070322219674024808780246228428,206045836276341492737884732717313334734,195422895305188065962898868094518001431568964840587954354884384129271095139827,1350304906396742453212466039501440657530364,2505891698349777608251844730367]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 317625813892265497097543738499329540676087483174875546674082186007313384497221348682347643448043424317015247268148167058984683790877281098247271766711718325771127504868126457092666778626345200966092565453021265834886531788353170815197753127810354846887152037076613511667862946103433745195674305019245565315854083959684155464249292988797051836503410913530860928726160783801935025415899680067663591602143605903144223121355474736851319978874126131795129617467837934872573069568946466915943137714670971680114645381693600368445836330011835956809099898187193008783982443079776283770531849373616776609751580677574991112934230039454189109081234760925881496804178356512308588979625561604983511940675236604729012324240645529714814755235963600750073309415001924291678057341940997373718766842208042091711464547407846552931621339878044318027723263528130825389764054239385353401594686120932351572160636439257753293089657566247363373653456125461008284665104760382208021624307745189291554840928972452747064042946721782802976550466861882232724005483854009419787668353299789053292518768631986258305980755505309669488424068945995435372506185504588328893694124606593215237736761310309064862634254438036267561276272825165161005162349217549270197117929647296767923930461596708420697985786948727790212225075574733542119624360725741645702281462469012787303731042563643762001899896154965765799533716016893324714893904859699750254242719596501728540628877318934503696832092708905259516676116091711209908419401824144019419192473016798104864253634856371841302765272368031268939859773461617238393270151743873417894466852881658857977655273943010902071876502778496038223538228072668196464424639823216628802829427160872468548604810838468781146589233446621858719824746140339039004398522076576273732892323570310658040942428637740619698823247029784057349600019622957997992957516419257321509982395543129514199680724519311955980938765786598366045007963311942302275308353318770323044103474521866220513485732143486931270606980664380202809596164732324815167796132802030920423034912879487128440434731433227886077444372117046920389300545612208623771698670826089396323877664937309800846709627841807258160910344189470412954289086757972759161707207185179742764960384382468887836920917980471545634779501385960745719629473236173579651092923227121346975373620935046545697695581740539550840275168569617812166556913104188370924030342823813342831648824312426136118815738223906408532091204276556104308619956750007778366803182146267756965937802671201708805662005779005870311756786633524199133460172000023399191047087027718953347974841088684395860283037885617377940318148694624967673225886315091625598929743303847820949476591086515959137253346912123620599245321149408355743107920650094615015139198982239180520162759722596122288140933116137371137773064946920304676833440286784178009936324)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [301058836167914263832043123,85080409377227022490488878101558861428,73448843189182790923245347785942242132779698659073,27586305620232762796309869310385923,6106135773328862069097417754277331783423693821541312241419,2828597056545365772,1355834505488676047382635941555556362133264,61149761787264295569414107316995104530,4149686241715012907255869087507,3050362845242548155356390498071,3377179015613888547929759293210,50021464255110037936219813598887394642903229701654851376258846,3367308141019678094922330283807,848831030239012,18256308063623104982791642862755622,2139420333945648542224044269358,416357853431708103849234645746415446745666359426439262264914878284,1546306885697102685923231683514585120644943,1838055605011879023196776802346482838008971700225711678581559858774044718500454309,224372021893875006037505878019537979821815540439080742899289919085408942333951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 638382918771553928439848953859077234110054500164754742025443843742755893518035879762415824237509978460676813454835938884398017226338089970812755713223427737002088841198031653323538167119346459343751567387484330911460971400331474152283128403400059117409125778903075764025563384118598671635286853993316572874429150407696690239826348645564500472396149590015521972119744757441306101149494157518966109893966323646633914267254907702152894174207564582759854749831949866498570702560879113588712684580390696966102272675682766287274955068753305100792411593502589069475729330135491122811430728263841058372674944764290483988091160256594935542791901368563033948868559711869718058565506931536540236212651797751879250147565663115214218630632379071772194942827841779126381633341149833738289655477355922761488012218724317722057339271618395053103950638090508473984442384575289484860396792178754503159993510114260772572274950976305686802474824373966606129509224190940817425853321642594968751319795333480812654601546843723429905002612733917171441956292406940079155869733264274160325868428069420834611243512950424910594364650570732295606005139923392003449308079032172392379160681945542420739848183725507174824028183472489024634731171361243640382219478061433385114427528311508887026258900218189349323289109260115307621214252712275809474412987133128952029332023960014289601059841488577773564581192931658174443670058386282823729151495897003085659377090227441653760125174436119089752979622117946853049837933766070566358399360380634933781423808441448524096622256349738228749556017006586793662918355527525947811471883618487443961248951030242159707725432538016628756826841590189626461281199670027418003469192795804622538578249259713623075970065645486435431384177300796946564608727585268137358240089188065586233299825024142842158953194140027956049360383127059380192799521036693621988593794384732273907445863377792178040691103360314901593835660453244430519080749687924462790334809620905192969244412307887811994671145981675139807714874423777506264477008963919274783228726187836394463069046807818278330853285378056349204262068097064887169475414955382419495467807719492407541973262530860519519832634241908278826739647750918026963110055128033438877434587435844198129411488555304634378276582885039356839541714933440318260097570940402144919680682154237801395009763278457216503489632758587442459988005102042469546469545616913857513498059703333215234665766892664079624175447675973476078488417408216919963294817267855825847073112772456602510570684892158870907527281308563508237537101734197419801890658629463577926916507944996307700928231956932868436722682710400790439060003310202606542597273157942535057812605607017891977831484054442880911894045804924178528598841137641764555277285973797771061514944930864469597943595866644137063511355900011233277)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8965923240867039907622721346991279772287541353,301046291355035431272226930,601692923405785436535505747876396204863007952663257273,94768898234,20203270792871447859847963581653196,114632466637,90988022737266729628536290597486038375753897386285,78433863720403438731598630887294116143,3724005336778040008708385939761,3050424501049752415786249101618,493708418229842017438787358125517093247787879716272538956371206465,43191389007891461655784859304008110841451054526769220391575928,424454711452026,2466248598297911836510059733384,3963644968766619293964570371362612825877095178537309536298274805439060420228384531346456269221609576346067455]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 108075511373087469460448680714902722502328017123755170619674017442605013208339285810980416397864145016587939499689558466081308996868447017878151606062347578777407237760647299745646159569978048494187584252509801707809838549476831419895683421121067791622116315554058224739982485287670062724798722837276818488563109639134432323966268870631528757019322791391817508999549237828331238321100645624864866656057027085228512850139574827669656334422623273672126884753338137178882543703905979418875365922005841140389792631890326267548145767833079317739759194597094371843546363222403590687351818901866182819506943363615671396552554068726296361148083990584375688544294833695431344005450168701348403898121745852828009364093288456226205278774889089289013280163266599303197376319056304016853378121106650379013239309766739890128568366559825609583168022788181284552882238480587304437495691832905893246620623996975659944717241594798794318096734618106627422408670226922268656317962135502632471803083697396188138622385057226066101946896621935668648157565001428848385675161941161094589490571460108832997170921512156548777668103720808655177593677107204881896845673336742911500643719951821898491282222989952123818176631123732385222426552200719239990329135527508990594177871948600866590718780808338597227639611897822442256623648270583452277752199269465438141602570611821602982399962983061229535800868760101064758331324434596630746022405410822845179565488939064404375945009453470176765769187822351440568038269943354588580709767294597505900377308598973905009298400312351435119148504633418271476234816497310250418554768896683894084602254499271855778654376538737877380267139996726000708813723134503669287297182584296623513286001649459721195614271751065876383587546073979125422359336592738095000280869560933762516611866618203412201488049516736729143276714275026502509481171988005376495600274337471942729900974019524180368262576534889295711736172000684377023815290107719418673661534684838770588972799051301521753534891555801469880017507455287933358425508743324081567338689033365799574187338841571839547483725438166175480374484684623611330805613687629273660098818935313545703836449485114306610057505192783201051770941892352050719749759086347949775809219987388158094477977653105250262464154141219995218060152173426309043914291186841548698343803519414443219929082968406906122814605672169013634113045243752575355444122847357789155919406301040863851457764331638286307417310130731962918890737247684321602874673275410725862460048399076342787146357777834723862726707467374404987646174121622568290338878125014383363125488266740327756984581905879286056928600840569493609451007424983467275627953411923008541555358066522412105449547908098617261316439357605710669641006939337937067088377535656870674400599174029638298238619778367150634964989)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1094473051863652332473476726903447536968380,354084893532862,23041728512204031320828364357772041,23041778062449551578873322191332106,5174252061460043759619894924579460536733410153,473729552866904322301718247165230712497003,2466248598445161591524988691310,1911609144309572031850236912495,1911609144309572031850237338480,4732909005155857736981530164159711391139743584716231156606,287376532375406765173576178054016038670180773959967616,3477198974897431438,2912026415794724201953047146446636512440720557254571249493780564452351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 216070954825543302874894656679827758567429464900171337127880933146788245433532645441907586155605899945816853319691647978230378068508760768653412468915645188311726005422081907256835157033283539291448819598139853906511025489365157210704291711020844951643019153685025486347616380280978883426907046804750975127994254718976703297617908665099460824300316204008846190006133539657579339564755896126646347554039087431246045474096806546794158475417077562444179874695949574839484250927850049040830427905164061248596974859146144849053956900882986432882296123894920394455968358241711453900858266942266708862732129500569833176296083286645313767470924627835645157413189670837524639054719238116875891821179935798195098475758144155285684191879460505595061960013107577174760339205398142233650214570955845436507174625026884456619837100253595729613730692688139280449028319590924446211185253120151176935121392279107059865314282184873432306940311366966135357724881055070190229475778359568914321278604647115221937459367519548413391547654313767828374169785903174186432133201955292326864787678478162098188252771286421027947621036313415254233227060079225611174649412319013117600320762578785524294123745828561307972907679684856646865957873858203369634155629649468945857644999477999130979854405969628629738543075916821197025169583313546657262949245341863335551138234998974721145855932878434988510052178325941901605444879315553322143981240577261952821315163508081929858536106412138681382673033774790354501475527970363273632521292333832287928635760747979362497800141960401349345433952918416771244437400719174581484972074163050442571353051009169364695773690217480636998697603065475713745249797387090944322551866869053918576383771401293918373770752085627937198284537130336823565170563123507174312836696137627683359685445154192748598032603465987548422171187577464799643528671243728667430334230800049231464377196136596261321509749150047479594006162534109610327658577692006069147094823236593998871034924186684218322908760898160919936182735499406856962073262456382946597986624296391375340101582640328420959566288151636620025498988929184243823717515979285501856256503591507750834286937784981622588901756005456290682133505985963451888405270747866883296071699529267098799789974053615648576609060273167848146098121008256179149300792429286963001299512772013712150725746490392435449208441898983495168286850277637662358759591669970952491163848280075712697466873665594896801676086301520648544237096393324104789904155756561674006933566636823337522693532568454604561324439534090760212430405510907832712270593879819763161680396208674973501105679568099779716022071694940400680224518765870047626767205619800756513445442404442181135367467729277342540306857234510748004857079956858451228530888075668374070823816678860234285821234360355968)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [64474616915991933880052187821265789959,2297893584083225809997921526798,110338155561,25152099518877025883517150947386413,3927268625224672318,20203191571962488387134760391943232,70525840083318986578441534602953101492107021526201,9545742616028836109302650022080137171443033420,122967302034352671436524278845081789784,2466273990020038653000773936474,10385792149421420763507960182351196,2535534550886862565075661628786,115706865011,301054260744827251150955897,80426164161795070421714830434681365886,301058836402152021991662996,2466248598297551583750013461916,18256308063617054180519488487597473,24849198876503512217753807207441648246156115922911158443892089104676201943,24849198876503512217753802457025978357557815591588671490522048409456911871]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 20535954530372051258413250585329387481733010579420921473387287007717984807966988046704451935658539908074906526486529326182038078006461620948832941898895030059345985048771089804013355930484282491877389384506501545330525754010605247578038521322365504978288318024176891409018256130630885082505704520245434869276966665013587185943749750464528068244080483093433145177046692704008610804033784762893513218900526744522229757787259677246272351633092736132460396427705297561740141755753781793617165943725008981197764106180635428888244985900706665188200243490726760271336161275900288996514990155659069916602438437016085699984680558592543542809856056825200517155655817812566674196668153739509200851894759399457279163853205269147865863279752780122482682931891591088087370361256080133462699410977735380249927941611841391687203522019541583414642268020137348690305974395798366386026702427925525784791020966655730467276045382200103393570888640743094112556445035085851985413864735048856730181426709026637785602866856700343164288617347492286502796332682600836890830483241093537263468301723676844171494903204627784808906057203115154062042407006094340719756617405579763230885436794419799857108402520233686720152201465740805563283050810398531534361310828390782476984012578116761509602748257436546500245890341830549273372775616745406476054498744275141851638702764348156291284705961629339447349066548563314043960221923896858674185656414089221978963343066791371408224760998727388663201415021143018954641993764151207447598920313909794750348153674157776821329538311636436602623518061731006858925606669553692073537076536799318463529266351620737961955814150557119095737882925358715122383484026190615917716368416950191023822681802768870107579636613623919870770473469794766080736008823395367514289363031908259987435668416161526076323854847686061930984413121981360163738223649529193437175901828127569998041534908386558822871621349261840638530445564003620115602854351267961294902817002016779153920479446551087450176972624194968279371311597921509020314079376218350314556684503551541720146539655545065231563340482839519779122250886287426556438644830694483972325851516644772005549922585664354033349329933336947521720199346943001662015929961709013751121166008906608432213653835022061311018977762845707208700364371469322636302829167069916577424259300303954203870626267993184314795127294907894902111412664100155175954176221527128003162167020922147619318148236902699294692189902009529693055797625139562641511894012269598443069911500904596969537235456823956228064842183572605664163736510636405949956776872174031960090825987998902586884521920166948338584991261611878893121781134225419716553476164264508221239115553022721310114253103088927172882090476412996180829825702007497374722672265905039418552924162658286658823813799734989364474274952706389494880989239964)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1023671057729404725362601386638446883415676,302259497341747719458072189,1862103543383396468003066148295125013898884,757359293065030095959110422429639141517226232753825431,170156843342767537200156041781783733917,77376122936265260881421983,170824621822420420857765284842412713757,20852822958205572092279779831621409,233350873107337140795516706,305891439258179782158493480,9545742616028836109302650022026093975914587986,9545742616028836109302651793489985804334966702,420053980293039,10036386256250193521658135735663576993850369975,2534537795911824819919827795031890724827280753045129462765720011417542,15057025388735311986584709297321718460969243291134962514848273350665654484136941103085,11106996267632788972344340112012994717487998975]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1967784410956901710917510973434688681722478890805343702754327853544897258364224158100893259484410725660138870714947722272304864403910750568397595826021135455300488791987956965303163845755933909758651599911483504321327945232583613847777196353631741260370346797609510633460002522445027636698177545421823969858760192543816537680705961614730925341579524533903487469039552067483654443999700944294067926235790303805336349727119645151040462468878671015439067596392601737504331919533607803882902363157546019299062016070342207531426338788169613110256858540166022684630349720305852363335976277154955564501094569640926793199185983770119712136913600821911962455982578476058174748086924826502370993197484497188821436003653769788391299582223764386299165543507500591911992464436911172724317082741800884432193116338553492223010050997148679430695245243268086088683402065456022406347215291159583092728165361765782599637503762435215235982686680969232349819799325650147217308150820335373427261105594552587818245496305743507679338563866257327381831534194563691132559160405870274135777237015638804558156063708924055861800970140664966225368569727222935074851217265382287581570968530807279520659821318762450049191453099710369488221696872746617162784134933464392978438412166353708252381410460991386998416572235324496774621370305968840951261315364277235483111537270005454182095925412801034028556874864215623230080925870279754359433970568956834862293690616254770515751664950650380008935203219151312985558431746261262526290353018040439006204425943216204813637599352671498903778708740913435798763330143713753520297813841265045603943543414672470801284441072374332875777077346927219117829029732912781520689802838292103808210153419848035793180146321079755018991754535461435541479696074655919971748800501879351272068659066074091856918238176817924240114347484685852800602910913546231744022212429281642530156430900152247558229571485742191358442629624380261764132203935991429869936817518467826139584568032299144048554235533292549951777415460859462251629641600776005770676392629946524360560859998672058067772183743285795954553979339674372282016453474100625226457103071487253597147724173570047179127114903382257061755281582770523503276118712775692875005098249153146392999607056052877356429338087462465189171746324027866999907247703024023999339780681328071991792436322821432586851954882886401795983220977585065815041028867790177510037125430970723480380851313306293945778787891933192469561144508124699575494157309433286965674246794041321996813308954851383122156419598040478090207890792830171814604187946243218831579947664249429999303398655492771135343012449171517378544588995612105152401032308152465733048815779788539808962331294742617911151248567526720509146448226050003011833263663455098554481439024214239720147573017728)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [124959845914233975263989402880968927587,1007348132991891566764310474477054397655406,67601988852160916103316947680318010122100921608585,264782796933714012697176459,264782796933714012692949388,68698784102515048886026545758169695639747078793671,56448627861063183613140328769412974499633858501379683259132373,2416735828444972180940004829654,2416686261896018120990119832023,899408565119449,807049588386266,168167544737598028587369084309745052127,1862084288149951150001690978794,181851080203804941039245734252948577339757728051394945566625125961238531549693,975884848368018589085843712337678408597041318810298879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7651546380668195487401879252792572701682068677013483310673710567276272347398281050371491254855369152647687881639897582387671697928514762174879257855175813095294606691224082759952849786106043255596583605545190595703585915421942345644362832161612356943026229852349874163223415444507464989787049905663215246363695335257567528845474839454535475554697461883535941503119431211992026059895360954272583317465410456900459140858782184359691719903670221967151735615581356288997399558258818700699620593428669861413105640928033749643780022267383060730020014878262692462853060706390023934341488629103738409685029413071270005566216294227325051548886064842078709992141960796577000966070986745962715797270582395378192047878054491742470310133470070893801560867707530058796411095599677473352499643866783768912052825947271186870274198159125733772573780045868767551466549304098071631166842982881181102644336774310321439202116696189393459662509894793427706836514807687991241397761482563840938104738972067478347906009281651063211595517138573449524582005445883822136128169592306645486823051677954186038631658544995799032851446770530423854406318232793153767954072874660096484358919196744617533644189483764803143460104755090150041735241874637080654082805943317167829247081970375744238156239977720187094042338096243732372079279420101654192316978508105843536157678619303564630396449370677122101486814906322348888630401313827148999810748843956314441723243876843827146881184867025217645376245240580245299005047797396709245140426982661667982802904872923979817370201827601844321792395838793208079004965713024563954742229058018527438625711005290847255561722375920367181865905202971652986229429510340678599345343653658623607862283626730860042440189967605526083183805017306764298268136685564539417154233464711355261783492475472594351599285920565335419052598881338479784516661437482402228945223411680281831600963182123993565838764578292329480565665766592101800965883346527998315313670023698631446566379572926139581951640960896750283015125698839767786691027221778665879817181003306550217347412971584338853606891743278875437405160874360313441154280469153298025228291120294467890588341412290997734104582529922285172799723037540990356111235451520770664851478715588266214954749015860319611309669565147806344198168711629785120198439397192018589942253457726907733796187730225083259288827989828249669187213890543473100835417803761797541677520253101213070750359066284935564244687192038117821541675083625686104141265404670309376244842408612241947284440407722832256415289039327790186425278794040780057726961588542817824643510038170292942429874251832097091695207516858291732422934167140765389083290982054803294439506965422008820393754519551305887457319136412988335167347133612564641215580148856317808715690875321172015384023113562102734773)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4576185047931005562,305894982708748269169420932,2169104299258444046903465126533,2169104299258371978308670532230,2505862676308182929356874885779,106578553533,379640048090755726146710212,4558194785521609415,152341183463883870201981640,3387146615047827863366995225290,424454711585484,38771990615142521228229223497636610273146729514940014887840478,4269790724654967519,1393964742047174118094245398261563445553891,4090301392622498481251604572901,4060585995976298829747197258470,234558322935453017459272423,142242649396782392845598247279793449704,305894982708748277760404275,2505891698349759593853337512778,2535534550886862565075661532004,3495195780149554148,2505862680293238163808900164581,124962036414471169644395189184107817968,20771693319789193766187501253209074,51428221688649239409940036192581128041221101271513852274945020,2505885649883810819767079676927]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 490098154849200635128612685238123773155174933159080506733631630590159086695052949854563360702452246554487304420196944530385473407285122428578566955279081390131171272182129796307460853594571166291933103197329017075416566748914149652152097010150621466815968751210382553341652968625091914172244287066587008101636272359303482870675502922137614551727901177020791892815214312727330472578948146933939860775530272885654496633545829918377844905874806018137601483794866167147929998239864831778898917346811243984416793246452139426976909297094436955283733325210020055151002526779090993757227201962158141063152055720523502364217091341426284172399623466803502151394094240794613132355830248168918957603224537477929052532598054229391509447888765097337023417749732497933551970612819368588688398868226023494022757303212905631329897432487350165539990356889641212908303373927039943980297103397168052029926312232961942475394596372722563301369499402177475345905089323438122562432258967712017115042616963585728223982007709891101053775585743180557917500840106930223477975340075849844692483982966254691743932893474623978633861923500988592085276407457181168689515225019503825947683010759781084503839451895787040420936380571351053826845543555981540958698092487579594708276464382689984957962070616720883885510617102026626008919722048958330801350079794179492176418689642297275236257918243452973499629412533753056720706964479615129953361759798962594199273014464939920901268984354485789689100389222426512508936180221511898646185481504639327614024693503813199333015470176794966601730621311003339093880928209107032051060383757597114763441244770396264642307121014568899613091764435959841578755626340950744140212117872462254596838853501425506020019739010306382039672805812866643589347699943130591241066001941466057335920447709340037197838525712747657433524428323612789933201726853901939173108888052694564936502116351862944966562073575993729927546141616493263949990231327517436810474186397171140644417639166706179732326742462732811104998297518045339690249092027651661759108157300502953357441103199868218587590291767411549909463404301287196482472546421261742710320980565679338618982619112426603706662374729932758007933781546427365670024029222789830407500649797433784863559094467539351992035381144980918138162711975058361856904719216552311509710997323408529019529711425736768399612948591962743087398262650021258297084637606475583955249699201543412826042595271949449097767682885840007680780919651407490443690474540051152117640701038242807263483199368750786206820411898495697771195086115278265506008728964046527974966521457211069244559106604372352777492484138574799459940715063474602359258819104542845865384655595827503951817394213867565862381123187584418993144884331962954922982779106510090746305016954799251032386113461754733450523183255602969688109091006336543336183300913533096466455377243036643764233453829070022799530821)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [18256367490792277119308428443757575,301054261105148214207884370,113277795925603535252942007886813411369486239607955,23041728504950476403140589309537430,1377591971665744525465140877329107169455417,890612472098107,3723878398533872666537685200189,33798524838147258461524,1377625205367792342378367005064410045492569,27451655842929079561562,20609404334820431904828353087614311,140913421400997476972694440219513105895,142909292150690819795991187024155651560,20528215239011589603458441716706796,1030863553302488101118136799950283285431471650140486848952714890122793685700092127435305659903]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 107758641736084440484545098140179754839061280995895096248440585281159432372813283433258132516005487532791497570654483811000522090760420528705474755094097949851379599984840596537766135930373735541989759880931004026215556018659663081476389868271516150839899638459042456592651217392940597795011542277336853038464239747412473440762094562741648982330130635123713777386620215300299259183178706320638611420654170101656603716762207877862072226276577415816661481482385525734162755109133237041707570784776283255631435541394273917022104542588573349043671717138669556952718268809618330276462693829234049570825808013620276535402590020995424989158087906342786170525945406107116267698677575367070748407000741094158846797198804963370105692506990783136222702620336011582087494275986689197234331414525145140790711220979939296515728502893917155142022506524010367951715480966406764113883738541625464016225275946250377598104048446569712230859816096840989270731615743256793423299154574536169921173069261279245483240430353409542069797046430427230798355205909700178189352933559387275492364987154591074621402482175477613752411439125383412621743413362306377368138259434916014124892303313380308727717546169535222216764373869350789119647368217553458740622355427190578889585001806614442048348162666569149313540499323957140229165018493072232088021153386104231929238453509995084927276030938465500342214493746315632523688411637856129859499749540598986540868142421389142326169706306423798134752528412584468270220352253589192643111205408504144154571247140822084339867933397342335789694905027991638823274872717722600862601342222917196345247531099412054162278748779433913583030696271882203177171106539040129825990545902389480174401529648983513274632791837758731085078525688888164172286666644619886476501638774177148859994080767066487969877600453350177636185869956774231420505534643472298874784314237545471447504866700388851790091079884226894514502468693274773329626973051637438457486800521015643213699262383196175633969318942725847741567625943166310788038529959883842490288367029192526000863808932465197678195048977909075149135730706386054652628946775382013544394629953977855082747110086878794745042689023957646104183869879044542893081053168297152134295032463750201092896172149743040903371346487993886462907177837799383672459641749402435488551063621855794532798056054754181166948282106681750135508794790760851098550834613518978698899412529078648061292259696318920461097044623742957611827695732706487731820491472355395600657752623674475731736208730241030592403237555676270465232552811198261055698338023829531949733693354628005165010966680698205057664235522775925409321535363955164640240155074326909594646300118415031129929160718658089473965729289188245898088139732178274653618368264943485786689477813560888982880734460658216)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15253847796394444890891829796580889,3333066186584501786,305895277676502868505538094,24339961183164980600138593871474254,73448843363407362786765828989931790948361773952638,1851306234759358400593474236483269607173765,3050424500311774540058531081862,61873392479239915614567406553186015965471364992699045241302670,4929068438405330266430641514107625074215736892778965282503,2466237713389355454774981734093,37928739726321105153743,301056770132558216884530898,170156437654943246659408550910632570580,20203270795285166491482262439505627,37783417958417406111453,92448587672517905919108527056786173787339493650151,309521759861312199807741672,2535578074725432159117512683244,2466253434148836410800905924342,46003628665047616748175908675170036402533959484089842998587140,4053725703806267141,5615677332029233974953639438004971324705481848050405748490,631625224633317973171051494762553293811468,1911606725867618977834671845133,2545510613244387095289786314513,4090301396164705704361229627155,6106025015617209929074939534384045516117497166724765757240,301058984030176400136875833,2545510615753144289314285072186,124604121355436732606149820036263927006116352110443,90987442847086913213616773157444257198357262544789,3050362845242548155356390502294,2535528505667036074293287661463,8386082066361082409464788829208366137697644460,355469363211957190441858821155958861153656190250487799359986085827,6459258164509147195804610199873185647643899545761077831718101327053546041842899263389315355921381587280900095]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 856184056169318472395998994210841705923817349395518454079360598357198129532703254513103836782240530432208256799141171464086196579056938305492027289948571786969076500519695076709115203290132302838726740642886486401219486419879851255076304407932151655982034817427355717096241551312865279148017168720790167631047073829607301450282846493692418438348522693891910672416467869701824198538933254793082003485021863285940376249763400362735319398804103413626939404594011089481361370903393542129176458808371214379216321486210742065643720310902524755932536287927128495932490344462193069727960012289404883698908415703491438392217405842263646046180629343272015837345351165546588841029960054197231905886141947623268294928958829579892212426870936208890633137982383145870039579967703165432542716167457060555401928546971934141438029745621245985575997349612995217630420077941024201016015551749597958736995785888339731608624644962024497412073176259648123289853902835620195257005905911608694236139180961229805119200162227703319104763121911779368395923056863760633932780349973742125904775408647850944265214046681185305462708029734494571863240060297707625146374538650750630084534595166243441411415873553326137952870792311169719706103457367619876330333704273929110873880014132855782857453036248075650562901539394736029065692644898511310586613968686438992960991600258298364837149636137607765725855898595498000325506063611059778240600175143228569386865201946125476520346303438597476697711957776253214902084798331127005039058615618351293522415518882509835264329185650464974384692944092886795093044403052619844310479471908653458351626609601890302557474083626490383501312693257724149593033211334384513923964336752413610887975451122667615257090318945545274597760429000097205707255109511110771509978843090108538987829192524094315569346044616544342346068385209564018984277924690484228677166493740684653171597566343058680374300734702887569100617774720675519902601901220321799988789549558214782340521521366622849608289238168397079696796983346382590168630156587595299772300288975320960039356104440117083882711883614177836281982720224983562786290610421285554644902090924249914069006638343941067444089526122624130607607881230398002286112207202585118424432945288696545141997299410043830678815556851353738801189478426788219809737579900142093278843381541127270329098991655833800787821423166008209038497553878965711215161019318192887312106413091523853473226444468209228996919834609998222766328969174958691616612349867205325063992960322575209226811691393925808412598216253444128876773737297515207660747443453676161939600503823385162392590323396193930512096167560690800276033605430424285110435670013772492266144963784667792226126529017275056768076342608169405738220884377887548466765286166812524588297228432859162696659637545930750418858415607062260066052254276681217195789149736635175565662632)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [340889143095574,3050504298417934283138130391319,82955776280,309521760131528175302455577,302259202013680962824384794,1677081660623732617976895814543782307311905,3050362845242548155356390502690,170156843342767539266191378037253517603,168163001349093792382283032612989481256,142242649703821749275908087284613951995,301056327410700447856767484,455773889440793453876883965,696978715322273208257674721511239638987262,696978715322273208258412663331782058979839]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2114567660027172389492000232623272360208675777823072867806428387403766430123988114998144985187946626313876150692104407847746904995294532567063826082525650605609512448978390128409901864299983473796856118293768180306929821577070629331505004419720219069049796198434654342125573752630976191525685316305298047494736180267280013692555622919701708013341079749802364991700474485762660102971548324334575851514143644424340385818317667555832849268715437619365351535014879056958970397484826297057401293895735170769077748490568815128064595580411401927468161988479539416009914764096077954907970525585144691716507631304309901060758557417639670192708751052162202524111975778469038059062106671843891941851423767207022552828034595633749084681023521543885288424034939377929652070907979939919780404530546128186349871382802849305622198949132179391997531467296064109677001969671601753608402490433605041124637476186071480888834658863063548568072588359781892672237847180089577109125830253765634734793616359755757084038483780920760865562153860414597419209575852836191523250875233327126940845386161954979087698297479510643994813752640075749967791699140185680794665692194430516386292206170345113195042877385908395463030497045993234645750944674386589623702325859874999893358538771427956612375499942330544889802222811099972273044974036527650028494791570808970012936403410153594860608854130676325863229188421790635839843909213652363371454238889783054973637942562256936826973402726748327661709926514139277748570829891102447615292435519544050999560377901470330854483768636715494381111722395047868700340795010880446482930059434591037704405204500266628029089687598261859257412862761815051809292000931676066125829876074303719131662960386854878809379890691095496821168045737877782633038762572393040754698457334864614002576521548507317922504990339504462893253645603795118496376188919493745282220596835797938541960420783715033809635272530582768541874519678602953369323968980773353078583414824344890138484541738537858482969986514058470624163690708763990913578164763602984974860097435110993833511861481646378727900282214356856933771010937535109482203912727430894257304496026136551231490944784599024700073630942342648030757741417779590054787295743214228234955910858195364522253657210207635192780546882950117558271523378920377059358084359937381288224954452544976552020297370880059539062180064866854687197489495510286767468226890442094884354774282526792466426245270054474520306311451729957612756346707491553231518290608689966627142688185295873540407317242734321843631761691302771856173611283349695135150925816835821877485174026528342069522278507267084732579644396168990626319351788524799926521575695330796099564434431593960733070613403209889837890309825873125831830637767690136927635847496938300252265196387094378167217405135850833737)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080409585204575425241807997144543744,3387117599499919468162947166721,24015403015424706445376282373140997,28072063238211637343650178900242950,24990394841607100896449918491308552,2169104299258281860110059516425,302264220284761710151938570,4558164052884730380,85080409377229439161536486642496975374,94769099279,297423793991231607647449616,114095993361,85080409585204574687299987454724551186,3765460127175422483,2505894116644643175415385567767,170161386652041192449024675478735598104,115168031257,22717170371062191611217722778858011,309521760131556759915737628,490423798215197,83492647454,84566520351,664292329748109851069134633869796220219937,696978715322273208258412104823851318522405,1109322436390870646735111729703,4017692511425802792,305895277550384486753120809,3333066190876324394,168832483679948717252070323144371614252,28485105885189549765170,2545510612801593179926718198326,4197862888555426359,20852822958205128757853289394090553,37931063962007004820027,3050424501787640197535750566461,1546413901288710851444382279867887061185086,27586246187015568027596031718470210,297424236767143568129864261,696975387951878086046353748768245974446663,3397062224620361103849825514063,3436676305877493272646597489232,309522645683343297752052305,19797969277202149430029595651125846,112484987479,25962752021863400093065538874389080,4089589554484490841,20284846164657877775225630957384282,114094813791,499231972635233,3278961418137481827,499224455524965,3723878398533530322596187124328,302259497341747723753042537,4161763713665938026,116242297451,20852793184773992594556024572424814,20284568798385837750768040214606449,11151701221152116982557638126321539464543416949,297428516934245611226215030,20609364694138969386035817801265785,212691976938703279594927185695593116285,14020660530683201467009,9817647000872500141910957034058376,4269790724655067785,521214419448459,168832240291037100947065610041845953166,4630261235785151119,93158355601,112485380754,3333035376366006932,3333035373681586838,3486193907448854429448966288023,168831915732862106970707444338844283546,4630261235784364699,302264220284761723036840604,168832240291037100947155715022963421855,124972663165695978151328805160670423974511626728099,57997752392816078762660,1383073712464175934585877076274618769453736,20609364655448620215342686585696937,86177985195,424454709588652,3621331758381478573,3367337155829752786761340826286,3367377053923592952672726725295,286549215917800099072881329,2515789171526007213897920164537,3367337155829698741366789124794,27585225980556892089276745263133371,3060299011276903786747347481276,27747505070471805856702433655042749,3387121226720118195213126382270,3441161375343194815,295012731402361804008796866,4149722514508196734446762537668,22717170371064847978428319687914185,4233834503991014090,22717170371062191395060335170433740,86178116308,64474616915991933880232384587213976277,302263924956589384564290309,302263924956459640847971078,91547022087,165508926764043886042559961003554419465,91546694410,4486062474621891339,2466271564641623431916010222348,24989077542822864908524257444410134,20690524069714724159100643477074714,4485992093530993435,1677081665573561743423397839546896877007646,308311062974120311470764833,111410459426,420055054037795,58491954872415863262519937797332808484,4269916056361251622,4594091650541499176,2535607095586705483858306315049,4594091650541368107,424454707360556,3495204576242578222,811314253111801001712489401841196474970939,4522141853205541692,500952142950795666339925174442094353855297,20528264790467068933037142315545411,149551212546507377554932068649052451653,24989077512599571790140749417952070,3477198968454853450,19960307793080851865634168985760587,3426735308124878348801060877134,631625224876736602602591955867212171588432,771865216299857,309521760167585559623283540,205373595795310695959771766013528159077,2535607094701117584954127987558,309521760167585565529912169,33797930334414243967851,33798524809561835746157,277818063068333778743005314008912376689,2047364698541441415170712255066095569482611,295012141214655439283827572,2545511824679017999915545670520,4486097646648439673,295012140674186100604023674,696978715322273213097510593123601095471996,85080571874225819489404729243267117950,20852486176853175639853682402833283,310729504278554814617760647,2436492093598800619552056554376,20609394428881085282891576839910281,3441161349841499018,28189993903246584492940,143572283456779782751252831329688793999,9220139765931151840658816836302365411592939800170072912789,265994379336696616186164118,265994379228487062647059351,27585275496949537648837711522050968,37931064005988006867866,309522350535486496371028891,168167707472305494153866951131046523806,2505885651211417709200359994277,225987340119923847878541236121618756548,124238924678811779214477578704220714257643586860000,2505892906980683513679456416738,1030865047093664347867344492508716722348747495098905790810890852537196914816445257356604748799]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 463660333203747678327557008330065668074246479945575451303359697684230597653847221850379449231728388675877415622005826596418429835269478852902370645748231426880173253616392537272714405777657022391707254826718179282837245993355772567363478844011630541368048844790243023593149920245407004455394416740427450936256326377714925510014583866031668238350703096241888649990168000209373533611252407769106507850739929910743388312602043164346898204134563723677093605438448040530081291106378054976277053241552797232501563266276055796239846736256511061774746266720149558632891525293492896419938261397872217019983915339869515061191451096888797970216976825566857504855139821368817522154469777396428054533223662120285907345612979029566412369236906144369393177985003323751712381996484646800097857592251322369577737464970931109129483748285006393711445406504040290058253738601667292848193522296885075274975361219971676485565701406250032062752639565623879688379256363470451714480565254094852646087356632952507303256261973100248674557689197319791146793007266893427415508452442713646511097791374566309948102263688873438661930723783559124329956329723830241723836560430021905644352442467990494929946437757751936245971319221584900374312864699672718206632187138570968864040522730197389081534832268300631541175637185167462918502644302500553434102753150949122758171295904285550998945595838815762389530385574354561890266474269336570248615763012872538280069359315937706528413432410221144058197099268281622207434401665091756801194246398335828705798062005395931803751028061043027464081815706751986578668544058549077425541821521605997817453672707067159698958965730076617411273057707095772341459541678568931805804723194280991103777213628577243388532184729270856714027148114569261257491707541588620210648001629868687432417948716512813430883878900196865919122803772001814827899111589599138957377974104394393859776186761541438451737261724448617705523099579081957605061544961111606352646112422412131596886661720092348898650105732990672489300921944610916903217188180369710352875076986179726091987445084455809826034207634825438113203244436669120484800091608289125470837609180025690862005965847210946760239509924988439443659196602500628922215595807748688952832095763488074194194907304580642333450698303877411961645900120408838835343821480784230801765247154587034129584501094155301014823480014146156076725403114675335954582620779480366039932606793195893633737059364736002947399984081374385164364682950784070647800064034674921364697367220471644056874933032405398684797243104845190923060526582184336392237910770976143566800561663770139836201267539681918063541535872143447851173145112305150723756255542096276833120613009580100255504469186554680741773982333310213557805838357266553486512048804184511351756970717077578126622538775399673264713334093266804179967741302811492341340113217570496742689537655168871252263218718960932381438023520548277910606587851685905072306550344800821056389769310517893697632162263753007528828865235804745919032841765891411641789783779900906485921572266472073648070169025549803918980421719134216692341196491284715483961431872589670305175245360004648999325340115225966883234187691711945213529283736859717946585065336921163422693287941752495319997333855101223209240395604256032526876787341240289135675819631544699422580596526020590386135977930459897144528134416538622568036277180802761611275976632154555001946272433843386587436641174024)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6204290327425558596791641915481624976897719029749747692630,37487801590909165712471,5709649634588562466685457512686467351556273240,93912765638861328239454428092369881861465687340126,20852822958205128757853288047850591,124238924678811779214596429411653565787938929390738,13738653004368069522865267968361663396355814553,106577573019,127892812598385640477007882960238261437565106074820,421294366416949077120753238877808659732192573339988068929064613185,40861371668159668497623019035863388936560641603804909534795283340718126426,18377208008329333481816918470212505572953699680,6277859084082029777570462328640987698734862213562143225190,422945496777855347210661576933777807309844938272182557493305161072,556418653631857,33913100087572523981766689873868146,112546733021705948384477579415390457882436849775993,673538884848700390495872496288537375836680875103892868,15741031743762769914179833382974853,9817647000872500141910957033960838,5174284731890825075647195575936380378104345996,31731876996959236306318,1992904898163789201500834469502732282574223,83750451303846196448264086835042694549,551988125054358,552017921389975,551978998248857,4630252431102326170,560818311542171,552017923552668,551988126102942,560818310428063,2720490848776893858,3441066791841641892,2792548443888694695,2792548452478629290,4630252435397293483,4269685152476968366,4269911677911315887,4630221644776748464,4269911669321381297,4269872080459543986,4269924880103912883,297422908439403290253014452,229723062540984056469468597,297423793991205219368383926,261155133526670053709985207,538793985324473,538792911582651,538787542873533,393639659976127,3332778084201674178,3332782485469410757,393668919440838,393664624473543,3224940212033041864,3333057393710478793,3332927621004801484,3332782485469935053,3333057389415511502,2684259734639097297,2684468648290825683,309521907705524752689804756,309521907705524744099870165,309521907705489559727781334,309521907561374371651925463,309521022117658833593447896,309521020027724687729767900,223669134248026608568677857,223660869926533203548222950,3332804476238837225,223669134248026611790427630,3332927624226026992,3332927624226485747,3332782482248185333,3332804476239361526,3332927621541672441,3332927621541148155,3332927617783051774,4630212839019918847]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 402684321092093709473624449497670140899144010426098687213371844762139806397439988193738294066422682438913074997742573143626290287318495389161425842098318093258623811293914067918495009707136314908493972207911612796098354918781576603437856842994199858355196667795595308302436049494946199611775541469509011038714944989759756677627785815181506262695956958732649482831567228677302117602625055582823932424083294574077197753230439543485485143440484971441403709867985707706134814139974816684435577707180196230686676974832079080280361564122786860892073633691625373860852415759978685254945437713485197099638166339047184810587600329403716890864720113653588596424165913511794816174299308436172474970643023295724076631870610822358679881386733800554390331738321803640542937957604480418743493943257659980972192206257345041829492864143713831856955511481070455005177549753117914257767742110922403827371806839623710050445621178181589975699960281385074074793957456566206966104819842087772620146944654718059878400351114084287176371628007220416836931330034047575899236022067319793166719183415727904981362761724303144897226063150781370057456435968620225310397745964257739468723944213188162071091507767425519167521568007085650636380140406108263510275812924440974227285852534012016924558357362060516014404757051629298719799257666310723964836488088858299679269250660974439603025609142903432166155161262787384406599881299873470411877301267062636600260376081707445050086008601735432396527961125291129706810742474533706946730743210788200311902634899048114924582432538033187798793942058429136415575554649082017239108472452782571897911269742692975302851626296456309281192147693182618177432427987338001090665396296856654326172647478652644521611296063109365269751272123125503664227688912503852009841735987287539715104276702714036857441437172058717735099199464260816714313374076260591569644893374418878643544127448513731852951161177817555311472908117225265582058884947331214361028337317369464756009589560737021003085420925009917881730898828816409025034046989768539417530477454443959418977772062762892119901406629787005142460760556766685183475882707143405248142092083864766374859304733157552446864493237588452961446757784257379880229128315467187049803865440322538922190742002463137051627829959977232182234616341104956014265380623386765567998902270654657004092528741496204392325872735583933470242891492917227647107227855001617890154221007607448158990956855220200157785808053797786625803153457738557096390724728714607952019429383281179052740578985673303360005020277656582098627963396461159398643790880558617836526811220312009443035610211196437576383683759326199769105909181237196478429563271239744501458049578261462943226291187184976639293656351962594807970961014429005532608041100727124246280072650051865411820962712385756264809154361356256173207199091476091516619191274623261929390699609343235847218433472812539125818226563493385241914103163186798670147633053149226340729179139142932379283599989419887883420244960482838254385218896406961318104254587601508)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3332927621542065666,3332995816763438595,3332804475701966342,3332804476239754761,3332927624225502732,3332927621004277263,3332927624226420242,3332991415495702035,3333026603089933844,543220754494997,508035310171670,543220755543575,4197862853926204953,4197862846410012187,4161693307070854685,295012731618618159744038430,37045314008274439386655,295012731618618168333973024,34831632582670418064929,309521317409705596817258018,37783111678449780799011,297431763849446150641563172,309521317409705588227323429,280501489100014571170838054,280502669871779273676961319,310731423748639225838351914,35420937486735316006444,4576185047927895597,37487801487529836525104,4215745300034663986,280497946928769688545801779,4215815677369824821,3657349532366583351,4215815705018676792,262354761052225875019609661,262354761052225875018036802,3909388385118860869,3909388382434506311,3909388385120433738,3981659301863241291,3909335602118276686,3909335605877945937,3909313611885721172,3909388382436079191,3909388378676409946,3909335605876373085,4630186459330000478,4630212847609853535,4017696910007613024,4630177648204592737,4630190857376511586,4630177661089494627,3909388385120892518,2436560992923785840925771282024,4197574774363534954,2468130936211650157,4341929662417745519,4197862853927253616,4197862859295962738,4197618762345887349,3549056429096973944,2535567196015630295672784434811,4341982445418329725,4341982440049620607,3765220415117735554,3549265336306251396,3765328172625966726,3765328167257257608,3585294136009569929,4161763713665480330,302263924560206653369104013,302267467199971058545211022,309517775202445088764475023,36455018197915733735056,295005647204097173703243409,280497946748621297888278162,21253189493394981172884,4630160056018548373,4630190855229027990,4630186457182516887,20852456486847069137667561306666651,35421513947490841573021,3765446930887620254,3765328172626097823,4341929675571213984,297427631382417280946878113,280502669871783687829599906,297428516934219210062247587,297428516934245598341314212,268413411711666180753929893,268409573888082166671750822,36159041524848068867751,302259497161586142177212072,229722176592764179304953515,309513052259431098070611628,309513052187373504032683693,229723652944902799149250222,262354761052221473750300339,180149428415662013641701047,180151495297745374243763898,180151495297745374243894973,180151495297745367801312960,22286297262096659560131,35420937486729947166405,35420937313007109977800,267186922447731448232195789,2416720102963413102176917796560,262351219097215336421570261,37487801487528225912536,295012731510465797989480153,285338963446048150155310810,261158675986180504375539419,2684437861965248221,3909456569066862302,921960546025388085274783215003699931918689195512477407,921960544910307258571137584001658103425579144413066977,22876593072465029019364,285338963446061344294844133,265991427100947726281357030,280497946928765282983098087,280496766157000580476974824,280497946928769681029609193,222468326815498380091078378,4215815705019135723,4143749314888054508,3585291937254782702,302263924956694953518249711,3008760807616198385,3080818402727999219,4215745327683516148,4143678937552434933,4143678937552893686,20810305385084497082106,21253117435791278913276,22876593072465030002431,268414002007485336626476800,302264220284744117965895425,302264220104600132871075586,37487801487529836656389,37487225026768942118664,37487225026767331505931,37487225026768942249742,543190959208208,543181831354130,560817236555539,560817235506964,560817237669653,543220756657942,543190958159640,4450046854564624153,4630243638230398746,538793986897691,538793987553053,538792913155871,4630239236962793248,2720363305428072227,2720497454436595493,2720497445846660903,2720501866173314856,2720490857367811883,2720490857366828846,2720497470005851952,2720497470006834994,354083282630451,393668919637812,393640733783862,393664624670519,393668919506744,393664624539449,4629973128035972922,4629964325499451197,4630261201156978494,4630230414831400768,4629973121592473411,4629973128034924358,4630230414830614344,4630261201156192073,4630261201155143499,4630190858450253644,4630120480041350989,4630120477893867342,37928739796697901479759,309521317409670403855234896,4197618754828646227,4197618762344838998,4197717728323450711,4269924863460915032,37487999839428291082074,4341982445419247452,37487999839433661757278,4197862859296880480,4197788104585787233,4197814501990741858,4341991242586011492,4341991236142774118,4630230414829565800,4341859306825856873,4341859285082584939,4341982440048572269,4594091648930756463,4594162027876661105,4594162027876530035,4594162026265917301,4594162040761759607,4594091672016533369,4594091672016336763,516831403194236,4269929250501572478,4269929244058335104,4269929250500786050,4233830075610838915,3008767426697639812,3333031005431019397,4449976490114365318,3008763006370985864,3188915817355163529,3981454775251974028,3981454775249942415,3981393200988174226,4630186444297615251,3981646106112898964,3981454773640902551,3981628513926854552,4017696906249320345,3981454775251515292,3981454769881233311,3981454773639329698,3549129003306989476,3549265342748833702,261142145667614917404669865,261158971133843769156974508,309517775202462693835421613,309517479982482315373721518,309517775130387494726547375,280502669871783671723472816,268414002115584923433711537,17850659863081540034744737921218485,4143749314887595958,21253117435799868848056,354068514879418,354068514748348,354068516059069,354050261137343,2900637035579324353,354059924813763,354059924944836,354084356372421,2972595670350051272,2972734221700446154,4269845698623715275,2972668251002779597,2972668251002386383,2972668238117484497,3333026599868315602,2972734208815151060,2972734221700052950,4089701713528895447,3188867411731560409,2612389060799117275,2612389069389051869,2612397866555946975,2179035627817282466891573245923,4017674914942892004,3765446946993747941,3585298547746289638,499230627215335,499222037280744,4017421998009038827,4017527552736049134,4017527551125305328,4017657310945818609,4017527552735918068,4017648513778923509,490433461893110,2436561007091750048834761013242,3440890868370454523,3441066791841511421,3441161371316336639]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 14644677749836055430080434513600428283638152112685035078943990159364719002894944127930704605305287611418860407842017665711864705693011017508020199508225064829862771034092498209324854659129644919033309577578151791841996275682619748040790087374143352174226255489777111225383965749907283485651537691647550674353233612626432447810858630301985678961259732777922203811574009390516201526758682974030450521144989577627243686628222820208424412845317718636094954494659600911551265429687446783152448043007096665900692732819594982514792521565326854263563399283680578624950638049448303089162665830582386126300099539411495615690162609935241561772493961091693218052738603200882256921925605617576149554498714015842423241126394953932387519748248400767018383706242275510508301507745530472418445180868716142312992328561195079280919024858926210691048523113730260297170479476163181348588274935441095932954515152783157860293477885288126722283801879759398609449918518937849785599511069113299810370786075182891640902342494581216775614892321967224868052166920546449409189026187426215419949260004385342763911726336893656385043524355377708850854045288008759096853500601941094971775754095388555190034650525100082220748697524527891871505775075918815468917384063305917685229542849404545870171953551171352563379684724804385171048532850069055563013210422349158511577720908619482066392917308492555875826077064840800747620645043786290510640500883892116274819187114901945835480756121623438974971888056201818741416025468189953054429511372258527218983857044524833676987579635058729298922929901754965668342004016584274593413234560229576659664442451818405329491407858857001186345076164478989228087595852923808564113606832989845356129057064421508782422443255089553876715683012143340115473030650470383859959347795404497286128895956563639935716945526056180960324962453045244014038630919647252095977443003047025956522534845910888264953209662870107678877256641544944090551947348957499275911195661373167774724414147170570910382676488118020248667893888048893328407918214660397743573868952489277623281779952439658370739262108885734230625252826108324632694196033523543534606718377866575928780398275575385698272362159352176623120158139683832826971654215871013000538829138427075309681660884256456869270210882238721218193600326907827117717020712303596879296102863118897303465917887964973644228424047154303176066661136895216484127340907776035471076374826336866781402818251754114456420041291172072532015622134684911083719441441458230314365965240509006111597192421803006274306413965252796134172029941933688125699620780238243594420553265276747078682805513175960290223782139629351243598159411738989134507807387388615679059455432348184477946366185308747303755400901728306032752697536184571407397848753936414135665260238341735923688882687758420243340517781963592934222069275644930880556563600533396618117539960763492091261554376900397306065968642771041643394975355771099283328099631074137639523270761503291842490411499951967006235844810019778797716541531538525299479224724142517971080617703605291841065953657438724092556248712306117220648913459457139607151515127319785267793470252967564614621648114768031144518031570566974450818483947725457691111843966173564658297978466708425873769144445413934013407763940170502962317024187274473172606676994655308509542013213748048345528071246172192725145440338165419620583125870072418078924086548517209231764070319592351345545992995004698059685927242515482133751992604935133382192194611851020422080026689295537308020560909536872692741222496123595146762461105563732359208461037298715167344923734873739718234477730048279254035575236751274521602545053206113216109216678143358955494473550911443174917256314343116074073604591996909945553860691888956030010217004901068214910718643340869088614040494812567134244740847068266019771580353839921655880659587407467966719699717274933244226559867493381892743166)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3441066790230898688,146294192876287137892546563,2535528502124990996161800452102,3332804475702491145,2468265076630239243,3332804472480741390,464018068944912,464046254798865,2792429696632895507,2792555049548396565,2792555049549379607,464033369896984,3657351731121371162,4233830103797020699,2720497454437578781,3549265342748702751,3549129003306858529,464046254667810,464033369765923,3981522959197943844,2684468648290957350,2684468641848375336,2684437855522797610,2684437861965379628,4269858886320011309,2468265085220173871,2792555064043911217,2792555064044894259,2792555064045942837,2684259734639097912,2535528505667036074292213463099,149920969902723888268982334,20284588632009403533236806792132675,297427630913880183925651526,297427630913871382463133769,170824621822409535507027457477681887308,921960544910307258571137584007702732523652290286598222,14280163384815243321601175026546770,143571552982982603536125794335291357270,37929946884537971357785,2139353836087882364922662500445,170156437654932353192896177976997328991,2337513715282604654742896785505,155535092000181944361617934612241922147,18012919081872868386895459404134501,355466751937566423720845385201813283236970645749168229161387341934,20852733812015337948898785107130481,2139353836087882386913431926901,2476107382895605861988705384569,27748544996928303738858237084252283,4017527549783029884,17525586576875933143062744788809855,297429992673582371052730498,3981454775251515524,309521907705524744099870853,3495186971437512838,20771604159087422028652234071259271,379639750655021936089675912,124959521148063292842054447580986914954,1328608592578025679411762939744185267697807,297429992097121618748258450,24989760928045218410403830220601492,222460061232799144765307033,2179028366293011051304884844701,18012958763662678334740471512709281,1056361429283813247735368671089867621284005,1393958755977784750508758297561774746417322,4521886712549193899,2535528505665306670041312147631,1862084285050177437724363208882,309521021757150925104625845,170156437654932353192896180178168232119,37767556078154060143476860806294486255352049052322422432872635,309521021757150927789963454,1862077021163912119574709811393,303475211707177900072777924,309516889110017674211244231,170156437417199508617318580029377231050,2545485220487621152075612698830,2139397364501550806588255910098,23762198919780106156244,2545441697534801590925790689496,20690494356734156765701078369745113,2436561002369383513182115215581,168832240291037100947065610040499714270,27302712593711668836576,309521315175629869766949092,20852733768484267264811737269156071,2416686261895963906239368542442,33501971603150743550189,297417888871136290891643121,2545511822169612144587790498035,19797969277193294704632836549916916,2535603467923658562919410841847,27586166844002296904693072131668216,286533720220432618821957881,2545403002906130392283575499020,212691976284966962229045864131069917454,2416686261010268033105864046865,20852793179936813270069518511356180,20284271680684641729527246727592215,164174911327233507700260419524506335513,4269685152476969242,2535596213187284563294736496925,2792563836246079775,2060145019929569753386556733729,20609364645776032742297244255598883,309521907705524744099871012,107012265649591006035673088230990068005,309522645683343297747826982,168832240291037100947065610040500762919,308311061802909498501118250,2515789166655327976968508684589,19960307793080851865634154219387182,3495186971437644079,28632319499235529210161,20609364684466381912979377129994548,4197618762344839478,1383073712464175934585138630035501831600440,499224182962489,1677081665330152987274858513061011467811131,4269788524017269052,499231700072765,309521315175629875673577793,1546413891147466435537289935725464646203714,1128513112667512064346177998357513168039700394687478100,303472998097889054926584151,19798008903379895936097758118033755,2545441694435748542561047165279,37930595356714220927330,2476175091302162770863695346021,2436488465935195234675234453864,310729504278543811982145897,229723652836627264710785387,28188804814406493583724,143572121128168637125428262566051461488,2486078611616013467498660903283,37930595356719589767542,309521907705419173802719607,2416686253040121621188981733753,6130712579608159331210999368386254300928684151205693897085,93911828811490555321381093750626220483420667656576,1851298259472384548687547827667235060201859,1851298259472384548687547827667235060201862,225987988235916729302416394694943193480,421294366416841311469577004408348295404086003252635700090395834773,455637106243514802044875848256538141544461594069071014897616647513307597114589873506567856193857263978542895196158463]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 443678336199269237025730680846270988859543377146917374116950923418319681333293359969232171833840381734634370351158556732405410916679107806614299836623790952212243668510213473067733889058592752206184465302968611666358248306646710763723436072170506427710654813308391331154548753297854907373113079809258033687419002293083720238756161387056084275880042078973573736203911830798566659945437481960840229553220150536039632753322344768222247875673596540076774770233494483473752964021089948315085087113933403389118099717673778886724909915622213981107301255167091473325147279651942359095477023404919376617680721333397836210826232390120652211749914851642653952744497724324775620489093666484096996700047979129688626565029772096485346210151903767858402128588487577150815563450333066969606851384848286304801805454832935000647043493211684065671574670815143986061687354402759787219340385236103355412117987718553713727585077701909696784315367958262270799572817753659632281157249669690007402898829788336374059901251089606405330324579092552141504653238277334696312900218643079362831791856601790435497588573616509318208903883002295310228648752030582718797751747802528321829103197809382023357862567034204845763689293074036907602778162439847227570324190967982240865796665866005597612614965649534257395692670678080660975033286242445498120799093312626389621462623058965461611626517041302332557724871603498047902652111930396960188195109101660315297473829942510559141746219929934798660897462265013219510840226233842872530640614764895752810203397353424696199447705916996073302664616353143597984883582787158591259870764414286407050815030229570414982375561880450249706437589255166857024236609134117371083175467232250107333214126411073370721727158555084899978569533290684327408771293701123500598392909275583640943271755099635433850703433836919985546001004885262387534290557820449090625496370677980166696189668118517117746849245849131443050811318143067526138387053960989640120948348457071944414467379384225143755180178154426058479908677486751187977085201034595777192289966046498790054350025209954480383037492510984919020679741041134858740627140501871700636062532415094088203095236155313518846894256442951819047542799789927717774789807795736582634409671708454697780342586513502608855248675320663554850127041152601156554172743255058846133708121929012793984864094766987333842821665743953706864493315914962473119743687999773621603159547455317169876403788786697043506111539944930638253611664883424255752576235303955741519195848709953521137490211651553880414726623208443529852879617699135717344752724333105768407607259306029736063804269741520346387621329753132418320326782500610875918016100170092846232113398755721752001803271726388687105927407142980468782188872750735153574299272796436717307117266796196376671844489631756243187309203257444221130824616205365032571694080302066112036922933372308783748506610265306894077344036920148150774502582357371633328316990131830900461400564883970797785796042718330338471316318339545980928481628342914621907332638363197781325538742874586656808014375546205788694140636253428318973482474794576493042053285181004298778905780802619266814139266461209138628380153051592706250949034206483905059514218567233789823402671342233147484538805525458618531852747984347194409790123949114878896223512238244964420628032259581)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4610192612384176654859104012571865392829262228847669852782,506859599061266365620393192342203554435803613249634431799302699639,1677081655106392281731021973763806825593465,2535567187750768374711600233087,4017630898506545794,2535567187751218787452505569927,112545260649824537756445893344666084090872527993481,646597561524917072112302978412649396959350997580921483,78930366266410857151555290707096860477438258985630,15741031743757899559373601225587360,12692512971774623496869,16771184065002784283300026919753916052300118703,1361286999214213096197931830992633693354673,2297889959076888518377915169459,3050428136091370625695795526324,280494994891047207565015735,27747505066844585657975383475927736,37781093810695121943225,2337511297430172756768174652093,297413462301160506066221759,3723878398533872666545202412226,2545513023125555517072731814596,706469438848809016018993526022289410611342214597065427,84775480938386986821369169630108294216913685592873,2476148491095893371218196872002,2337482279668384869937622956868,20609305285107522151037529075497881,2297877871588534866887223557019,1862011740645608634874955480027,84775480856716558600392259237653598053315059170273,4149729768505872310988493044706,422941277976900119765005331035087771149230545758132041776459168767]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 46281191012855063967053940713832577750792076388624686449777410303503962076616641133689957085445935902459079774551346820432294252251943292614722206755493976843906961922040947733013244409190481844891204786819716034863320187585026203469637484002499277253723704322555646660997227749978693963093151946954324797503202242113648078277682548218473828204622591815800352934848248749139857745390865639634724802592694791682248261563425946098143486654011679893530530180543419265054339355560656541187658133148771505010608624324020173832079657787896087747726475816862172298174999729500535500869441409636410547281110332610876424840638835979650612431133947140713083609602243196440280898570082145241294957865609086267660220725682517600317128359455838509935507189903069318467296981894164617148191423235044294531155913154854113573804243490621534065639885861862161823640580854851663092774291532870351841849823280327633501792157109299655486810603340923613388224891967005921746924022394807985078182523631829701276778874365862376000397191214940990842870386071514815859461140785155479146182765676765846138659640292539280976862364566644811004865448530084702143062775367709471512957889515810315582243809115207306897458801299047874981582835627160674781346815320762793211106788201180489610025757056765765759565055837387536176328821276156893852344443663303248202853258739188036818554281950953834856883902314641302854045102983197670584149057414890669932851742394099087807657272737672726232946907360979830259639226180641704714886464807739774979596481550365887158426542815821334129372374425450649978218410060834752094040716968818189489727042280783026559775880166346476836281147584173365154643615823998759548938816101333809148285347138295966197521960853630493108463384314610826622638258834953600232549639607139409702263432032621023248205310939191048711721444027924772119824145957668858419938766331402806960282040181195878782424699632456936066198131079645137356340193403376252596078393233648919348834730435362858370975813692184546151604453357988038209891368542600373580934464151107527405594269738401801593764501037623327907795774957785244561032068143711990425045511613216673469854821546141143531152654198097753889027186106612574867250492874799482304124107426351189824974090548849356723681639941117814803989108724306038993010176213251896634600765708299354153158332753149632365730859928343068030922518441466050963565997968115619577451728754627952501972867038132090829654941172436929331449549945142203314523051561955557305538723184127334437330478336305532442117467212869088850973547621640060686174292621604439026359660965706392294628272069140882549975994834515304755358288037726274811358228886338542335452347829482159192844939855182130466338808280547958475302354155106422796314535417480914918148597127706178841074524913764301341969156216445553931446078542251401447350044209896798231086751317916309148221502441452)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28383216553406118680053998720632959151678720147934291169812075421966810140,308303240815899745367833675,17858051731749663423578,37488053876026750942300,309512166599507567756426531,78433863403456934176259075679919947087,280504145394974048989363537,10348569440517158032274445707721386481117576536,10348569440515454270253657710273606115237576135,309512756606876441392725448,308302354759630884433477069,2535603467922793871793640062414,2436488465935303510184976661967,274447857017890987572903382,274453317362273776071032280,28042366006442390666714,20770821689094342715792078175747554,32765381086824289353188,296214867559002059860262376,28189219284110676770282,2297853680232361989286585974256,2535581700174491084164027530737,2615424214114415107931152039863240583779150872893254697208386951986687]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 352046792062644851487704070596634916819474489144999717288368038585930523928420711546305812657942140953465153711025658070816317378545537142678280600317635052755271238008358978821760282436880627900101577015480609845581271749636436482337764468333921583008297442466047940326430883990734810507070212702481497903032951250526704407451384121200383119379220724915864148424473555093545693592552667888342873405377880090690023816403784194020005555934242827003221079349167478839932175311181833590050818150765181216070907927495682973843708136326395209190570765343930629323191615953964814153777325369765058836585258026029016313661569508010713276328200677416766237050863540068523031735368131183429968435611695359393771363214148548945238018511809021347625086686880417785968657610498960729899684388432030269286760171876840555184589567639336189029358880558373826987070186232497253126241032558237806952485973277710697120239933634565470181814571317576917051203336922418712160367053357392310098729512899100727127796165033626652233935767004145726348178262136561302937968886632509800809445028477772583721086520953970991303288019656224599811400525144672593613061643218469761225218830708224263134766501729120998898967534037147821400077524152189956678464538894561426607364126272517645414888555059343673226242931673059845783001136267174255441883309632716711147524715838537396015858541338809971852792965793278258344866758628534661282913772237650996864325037543616386069740464292044147389156782265153673272846025660643918169881667057917014998367260622747338345459786834792478693232020411627287245648316797048145819267460409482521976387671518306748809950376354237405575014495539850862599668595174183119639311496874606888780243636514591602024300640368397197042395593469630867911433801809971362676649397625612180923013306514296993201480977491115987718321407445964286411715962175956434602503218802096766388918640501949956662935747493215673807239680248061868046773359060429561868775730749801653928056546153292981396580817634943689823924573733078549553972989701740877825071318403426841477655156342064982030362157445077566618964136206521147615437338600003366303544801096918055441692884351696934121747968285227993040780875929447145570606278154731220923813801845426014444410674984528103632738175485875621617245670554047966741539659714368050100540465703728708193648656963189560380701130412377130656212474197695383594360261322842501126411787803696334956126301498429392701725158403963661840646479273534539972012647535566832396457323863678112565292489349901602014407662329295915425315820485178954387490541067294640736321337243535832686997736616710764928831112275318869416520676342222283086339052395721086041718938485483671556867796139786478731105230797056990445040097276649319236588650239350158812175315755669733585601425451310709879160280137637701976433458477636139661172000797808789)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3733767407458171298338079653384,5296789533019686029756667299489560062729874928614943375051,85080409288095339662013562504493022925,1263253105531671639668593287199538650824445,274448151949577203980582654,33501971603150743682815,3495186971437448961,154205701358846635701732579001702301497,3289508459886745174131319373761516359372518037894237132472389131190084,2535603467922793871792564748101,19797969284456738140046415783542622,101210373983,1862011735332622067076780933021,84775882482488263400683547571212866469986458419155,3127699408921971291744041122173984358626107009137860560013140272496639]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 12838775067768673958721291932791478632934773947951739022846623425700341123194443071470074881748098081912842792229420581272134975028625670067896298992007548148843603172757279645211712053580199597989979527224567342852617948002629746954834705711618637603157096427007446137567771090414344554210580657985099507865371415465629974675247884046861486111506705089695930748115382131503791849708467614526912434557673584884246920734798470717109730155828015461291580159250969723707947411532330032172375853962764501002150330585752566553280014049634987291400986637995625255743097915814337229968618824594585954829287472837543706695758090268056105293139595577314348768449244853928548768906052644006724318197560549075773930850066656949028573307140174244533303568092042646663281109868116597311037770445625136258866886241093809073051573206490069088139179807384927178863097983606251402620172660764494800680129475698897241647037597892208423765028349130869247615298481234170293758781034633165044918919886428563106927575316147771624927580485246591255771440832110571041293100209956307617897249760637909416090006845179702825208265603822589867540350096652371291768224506687420530835886122376537626936419127348829034271684852922484964963017829376033216963589839001439165828380223943259022700245390247304886002365483621800834023349788465665694477716765672314484500213942914654920762405725935302897442703409638804116868592497814948845854952353903469615363281554766887931932285300331768901618443891067974569143128948761698318591335538306696145925632934617070628289159339956498878403953710332945409739011586555126857723660412043285146476255829724001066428348690727781097504296352525338307386746490382059302640754962256139838460677653126959178704370894192257365727860027539041725423034132401903392559165425211302632300672663294651660325383214009746935846203453784798428553623135557696077458934146713477816161351051495604170940078171750105187907573450073896823836119911947563780098262387987414169726936908952605119279245475563949832668589144866626971529088314378699558010590997613132184909606997941414173579717153895247814718644498378038588666203080674818602553462369653602397093414947957730915906185850090847125984288583294564671218704966145902168770867397590798328037512024007893833817552925833081771710649620169201406485381599962369574364606632496450705268393478931781404668257298314364596908470089119639314317374596246281981001456016038691878435295589119502500665116307802920544026729123343777472745137170062359340584299798665557651332771299272905890575446266479740365147778930418763370210522975644503972198370092062440384386082667384488200704894315474183776265485764958637839270338547633834365284094901870988436588192801337209461447639470789717992080675835874252037265850500774912370642471946631221941663731864367609665501243978387758972256328246229905941429607018505849519774105978724182712152)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [84775882482468987566473969975289616187075457204228,84775882482468987566473969975289670247863171694644,3367343199425580946204849389785,658843160796413394036049455066421544763611,993831348713937210406856306871123574883553318611075420,10348618467098265083798092037999200932604428694,23041778062451322736520375950688664,1856705551169891005766226657709704029553059,21252883145267837026729,3496082919915378285557447803306,642515589602803595958676154051202298626476,2535609513437371627699254804909,18300899646328599658930,206039913505679740117301949739347788212,2534480191801707951009319647409089436228905117262773963157225660531126,37783183744840985625016,309512755904299506091311548,2535528502124558650598915490239,227291336896332418174042560,1197918891975525119661934657561216760562114,4143678938357744067,27747534806420633693637208460542405,68300335483667080388884253829968000705657047905480657463034314,295012731510465780807549387,18824284858377510411205288843821516,37487225101557207548366,20608790212578713525710629018812883,2535530924108971113908731658708,229723062540948864044319189,168831915178197259782177167172718313942,124959521148087473276908174407810433495,2297894797731898208273553441242,2436561007092903023125591245275,664309612308520435584188337802003962610141,229723651251289825521582559,3367337155682106769965524500963,766336931846173153391903981571389267810714926071988711,2436495720374529804071376503273,94768251370,20771703225730902292315510817309163,61151384637548299113760397270763487724,302267466911670297811632621,186106929581523758402573218820060299760,2476107382895786019169014333937,25962752021863400147132927416746482,1921482435721845403897791398391,2139382853850481099796181172728,302259497341694917129945593,3367377054661895063384091181564,3367337155829680722555200913917,143571552982982603535243055822977909246,5263607493407412923430784125288751944702837247]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 980145863360006915824495341880365097349754583723935737617571427731347850637213408891118600389032766452388333186170933724804022720015687112716651486265678833863964868925255894432926366075912832108704559020741143394745082166539091502419016615546711614867870249467784688280879358334228363002483533623968261758736566207614590704948838899649431794704946132669958260341505411854474677643116219718713717756605907913794350742529286232491948090689308066579610760583877854981008412812546316887793300284609344594573437196566381961665679762109782605467676208161857830417163084910747745985390554042356282672605061594033792070873273801948851135118070442157253388110776590052403238781113550868444297231005430282209566785325914962644367278264147065132342042768080333362757494250476265315220455777390968401304320254984275724868383941179440633002829165186073316598002386375442570340346071292039220195445518293222408834763199494389667312970788666423486090216456721003191622991724565249977551864894957122185336469077500514042326165322542092847069615389842880714308133526091166677884386287245095835328345489024684432462090329875932802444008608785046944393450276326750751310132835337804436634772649831628298965816456766424899814476465112683763325915459261926659617730733943033627128683020329184981647003022588387201393089703123089171023773091720802134710899415549465251852183806492357896678263913896324981615681239948814293622379809730514663116778010794480832472220777870933819784893635412150367463894374631106885395940680473324844904119259829217476180606908950607008317288451340270729401652138145156415128888348568371678260475385370689119478990511448676227281054050653217054614254617973674974897683983037162998043755887151880777390586751519999765144049111658386583223303501237990329834206367550304896265509953971087524920231257371295959969181483800044820234273870193526260647573650903146809150257229507550007898756561969720388278896860883263783692581036025353076036880777313262019632223359658796904800383060572555260397325798789297284027798538895621828345857827988907119512025789963082569493621050680892390333628285243361849466904277992434555662718890987851153421796584399994335962321731135939056431104000306503016132941204748539146002884179353422489298192958266420544831484958775267808774058780286878467768297756022260942909060708216420051657637416539966385846185245153147212673892386759502144109100993329086094584235225456532028708771471382199706619348510911743383932736158936839469686618849089410982251417149958383076749437613933890845155223438792117288064917441445218452100021276587214513154885819647048862948442001366182656133325256225611106414757726905235317621066460972375181256287361499783953451022098360761088908723903721189288130765105415618939119713061714603916428161725872162715709042247568992899001279916066945282023980512192409292619989980073908136009690558047830063066999545012820719712078349140585370881355963423826560418223361158402964217114429305443341276168700)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [27585225980556892053241357618430466,37782823236932497719813,9411969098237933552444262029509127,20284846123549676965353822151655944,3367337155829698736966596674058,25962752021863400147130722219246091,2436561002369383574763356307980,25962752021863400147130726514737678,309521317409600017930699279,3367340786149004507199609913872,240600147714023209887351313,27586226269962689786492989234659859,37487999839433660842517,37487999839428292133399,22717259502745167768594296716542489,22718745070691584386488228943381019,302264220104353821057991197,1208822549387217969751414830104867672703520,1361292981551252815886559294292193940488739,960756330393123832502335259172,20284846084862132276231651339158055,3801394362704544297,3367337155829680722567013483051,309521021180690184077525549,2377058879650298387768500732462,3723878398533872659940615438895,147561833613978902646787087046265291315,143573581461640755020434902707264569908,1023668397245142490651588917350738311954998,3377255187534002279948755943991,1251232484648248329686005137254827714186092818102927934,295005647204066358923510335,22717170354137377494408116400964160,268413411711419864377475650,2436561008569110857401629295172,20284747071423048724094499526033991,108161826652748177763910803141565840308148399915595,25475914801686683556469300731494988,2416686261009114962061232456269,20609305285108408099301369525322319,89161948653543194526824019934737081248284939666001,170824621822448219066499261798766363223,267190907034479377283465816,2535567196015630295673858179675,43118223706132836927694293856126585830483855819357,168831915643662700091124699359790514788,23041728526713354999679941834588773,3723878398533872664338930385523,170158709324408754108167769054849679996,149920970028824677835391618,68300335483667080388884253828020691313300201883937737479701207,8385891510230503471861291036012365031012090644,3723878398533872664346716029740,8385891510230503471867337583806022219589927766,1682437114376802022444204967445564454749026,116066324010511268015686501,8385891510230503471861291036012365031012221874,14273266467229236316095108968782006500115366842,38212651389704038335567241596441170628972403851376762219223011616482804735]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 101186660527386844398346884080183501489607690391201750718610897083610885661075684874500338503095857717856689639841894554232360985364815970988664541219114322558700690349602242308627853257188250015531832186499329032320574276584324069886923170381866413241701659238057120911305120645884964392860045627525529740236170204613644922569088705116369224046675438820160002890341313839415566299339280877747515043526345010000808905792049312249060874230924141193104097780315105655314217056479255213500234736167153131048191326056221425326381757640223060908943712342347305722867998073102491142041006342281849798204128229999562928011447687450880105915082092391363888911913730775777005521013005918572403311164270875061024411592659891244784671955263812242252841109457427169882714967300052697334319981910332631472729855349549842881303145221794227429411478112645815974938388243801716576099855605204757123602215271436078591638316420864090111886321350528607417741029952635597743650144848758041936956792103196378055305367182130169196586368824059754571793286572544711971842556261182476642389781314418548967419879924353699592670201960455521036851057219469397187898111501705290224310854937996570971074717898521916723327364201134265557522780261723554440905976627126547021331874479719766535904768415338108076027752945374664928275916770652837606993428544039866868683236652818104900914631706080333323287934857251802861120022909296228713135472368111643901953628293647427535829514195476866860400699345475515647195853749889566545621064355563466586979867814940347078670216272454910001263024784415835842909669352755489416416121743208259527138004810022632133362722939895010674236842017200855343547211085045178027447295011719202822224591728198842949853584776380003414103348867475192413535768838057175572452668954256757297695454108417967011702402767223558147111510235169882491849324119952099821953926903620120451652369187630913512908315635169689362660242800723585640021484482649134298420001255738134112511080438666956931009678615251115862911262519781135514535436291620765799371525075812343148925504434266840956650480931384230928152194477573477966127764389783901092367742387925893307489031320403186354856742633569907266850761289939686045226596739610492560675965130285461483289665494074163820163989888900834778568809813828570212974154447950969087199103064682238905438397147814699070507403005345537684030427580142855847244196299924883777690469236358986345428276751146438019861882554466980674016586615382493771482670094886396362306149367488882588478904502508870594765310122075509328937366593702272265514661025476319168502455446888751988490897783964027646665217822344841889417190531342167481863938351994071716181047296737445365842934737303303317821313382927423643070341046996853209412209643744707340973016505651454190614790064967508552825112100480187243883419210450931413000639586113148823609510649774394155256123695437178506187240233630715359686618742155696651358202115678043710097542148476170275795320592215520052676)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [32765309020433084531750,1023668397244934505842442753419478153217063,77102607424233405043530158573735265336,295012584044599588632544419,20852733768484267264811745860142323,5709491717648499004146497850774396650685875467,6277763301649090195920031481706916917924734659819364566342,265986408937913774173275502,9902554536544841609347701503617460346021135748,68697223251808284441497615405281801836487294862763,295005055827295342827357622,80425677383954910489389835949913556407,68697223251821577046073054636424912328504260871649,93158295010,1203319542157798575776484728642718745118180,8361963212209162273049769438041973591745481883034483213823]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1071728344110963153590212039494885079497026176889284492658127328863362991549720006307457413510190751284015382609229388162168844504337497094261075718368935616198110653808143078447314934283112809759316588542518776342715393602399336248835620993479409908851955991101878114676861276200550187456684783964886577436672580661785941292341968958288096317022654839664295767017600863862718538586670932036001065457156284687871715613415015494542544866267718729442461963800014552362564740369275836161784419460040228317413203560400642443121632866519819110277722521392828302954972079316869745137418624806125286249212781108573100384608943843769487943429304095762339393790200039845378211022549605812516140969072418234856226977474674114348857051814451454395295240803331451612704634604514821865244098300464381180352525043194938083552048081179668317511925428281408590200921971086936413260661995926799216224081575626002409032320542331455792213777337257923144832362250431342411612817737957872233935994209633280655284066704951267392711070863469446264859301386129004616915519180124293679906165853486385775031944711675137615552852213973476971853265500901135232907334354713140180943624401134704251758701354800587807842427670392469251795499362658837897030311154991596572298427954177125047171558647178148039383364237313481026508974144733520840165143325012783751878162044706427703775431656113967025895322283854930166900071521627618944130370073578050582381064735875828088028786125745966408589186455693597866961010489079835484411374064952341209632047694708687390559141008437322287218904245141820290981432183608262783206886049926304482228079575468208123422747663529541376377442321452540013184236796701721357535384568500091179077738782331058141597532430831961652789477114143318961238911031254242751943559603968676687198315703246886702467939426535535722896003355535615033820516891273293547602445334100490725881131452450660546592582760942039207787183426615044807001575406519457072943942681281352335273254936891036701393595507893040207216830840780007040290593383778785452134708527549143207739810158978696942405793227738237785754520933935919588943673287910574614458301724113870583975655065704058954892453609478119851589775705872796342605680254222186014325302088330897324330778776045875616498959267666686981595341244451462358095721089425993906794036337739780270731560485393618707549251095113704533034361245752890586287205666452619654975981078153472990281977266301091151801969470290207375984793920938747791687242174580536928774904994503790416925773860909383838952714316953403801175229804094128378645507742932658078305763013587673742812750393686087638676834828531204477121060151654430164466670362266569596871375112613031954493136042501853538090909288846699692544108510505162863653652707766820784207365278243395101951248302526353677619815587535970603957708528222166449655386428)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1023668397244934505842590561587837365831237,93911427506991266505763264845881840026466384496312,664559416647670308181519010712497051993329108387514069,3109815400527848093798171068118,25152079655011275426918013111944961,2535530924108971113909268924192,170825595031374756858706264390955714410,618771989268334847270774545426947543012049803973129291789610141556,77102282875959514267145130207605475204,20609305285083760240568042748397447,1023668397244934505842442753419476005210064,1023668397244934505842442753419476005046226,9634945594162474329724516349024508405272201181,11419157682467278959859311348459307955276662759,8337434315417625508461904529845642050266068721183128176619,1904774460962130153343294662836431709453761401633584376254918178743337641885452287]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 28355710603464672893792852506061727509663913270144366573235368222672384326713800018732812994147195450576481294971114933887251706973855015905400169761189916546153731236567098788525774539604470424460883339803065818255657081685090598136706265424511947970683373159141165591787652403930544827395698469858765272055893129926429292904144497924716170548233717096705614098426789635204043136287234937959573386979427893155562206909291320536331845732940667184608549999899723623353802902917935858805686954566011424950731161497277703060864801393914061371447469344782410058150616686751312055307632981355841154494973937076381037851913274900223007201894270298459282991259501241982764223518474452999975952708148889888795654563962952268932568753176230289238243812315541318949816371766711090610832438482019695371843857042972513279772908998388738372966722348069326317944686756941984632723606328001669612307483070899388323762428387310914596467544007673602832508849847635271409363464757906255333316625152274430900587768787304508043376363154420895513450245368951327505444897432167369543139346806273016796377981053864762851764374661076832773106110483882436960114741092345063013546445685992691822832587969018536577581163255974125392983458410392930312123696399014880457007247241029667263399407251194756564767855609107923742568932385767655277478515317361490643353732603767665125977828056122238938844563582088291399316632073469466067143618078845053578872734422531725217922154562360474849742043000096518595658553322307456900528714850138382298039150689634149401691388758381338699220856566968207826220603991933032355666129740717488797062154462476249264342598883512689875772437741794847773553711475743548193061796165004798764325742546980983809801088632545396911749598501138989761435587016010224226075049563670974215395420255366886016993298832484105155193936265683531190832988337204295426219712765003337942418673486487774740481357763413426958659501240535152136589471611527673873887430420217761053247570846675628038705480702125231465663916669671939598295300900369048746654714467534295254610198940689301160579192962931363556655770286222054228518975289948113383778925301866526423669695826813398399164166045972992918191289562635171800534436210125126188588686480106799357399428549545032258328855076114706742523366224840319032619488401985393489585947168965741153189629338821747691689651661774367900773035291495361270796508773503660884892500659659746752351753127222206694833836558364207271856437191493348112486994962768255892506532403226067270461275755648349280173776356148768687026816023261562112956515622033224416419435170118584346310806516327435661721621207159737919946098537301908646456160685242167153182777360943816734029762874777750767187167113485727194638266527580605817485640086183701383064772241525033184847185944214053623179601222617154)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [422943688236930746137436945669241038324668089551200858666691086391,25151356629111296401037835660740745,124959521148063294170220062673275898065,23041728526713354999686539709663442,23041728526714092869449488091728083,146889754560239754446836508842313697503,170158709324451062379693569562927515878,91354736387314013056955009855721626715841270401296,302259202013434642422417682,9411899765131776734010606269286684,1393962747881067885449366527725711881226684,91354736387314013056955002602166709028066222197186,2535609513435678252242151754181,11419184905056632634936388418427902494854531582,11419310147580016131418171440149217372956084735]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 29977874858280723338846164364197264228782997844593548219747500551385466202356767228890307637523953321055199841308147581002583701721889311039135435189262118653384253035378373057485222190309911697913589528286346620021340447352011778099851962564549410473368466749550717843265907960942586069998099454082141825386760998556195850556709056088686303642605781505277586029905237768896302257792968601380423285120554682156285247827452605106680557842969128219563291681349781122442599218868723719579437699876718757950137794361926363705776192059692264597454939560825279058690767438716151073913490869215237800579415658746667680651419721464548771116073251934766449714165286351433391446068912114291107613929967991349117411972785624505929431410134535668856678207758578883904884461757561122772776972092505994342099989496892309760240021182075929740052579985633226694092492712444648479622965493294793129488137443192275325200854294992969243296889641351026422561595582488693107376064105161716683711766765537977763765967730144939376503614246247066587306301913068184051983715888861547976020684950713897874588802469662488165133825112770199001498049205610832365571593817203329648619505747366125150193418334466206360718889403222052559245502436756991380338634943180895883074733729018195704160786534012221607185378482886223237371287183531689757361980794166278396115204893067343603474931139613700034936299178825442438133675543917762665515131483919119483776984206798353786102397968873109524963394756091687567385315897267050802550182532264014463637971633618746931059347187508828913304580640031790293977545082537619528034277681526155588501658625804237147791317500303080801845237204033841537038152860774469044012505218192485271296498453278914577812124067692946906786285140767788131132044528401999074272066433876728961410822479380672355439490668551448136680915879890657861694118664864499969432240807140458636920392510223688689593705182108844884857415025017937708939281534524612512277256717762937417464678987379624418867816803677656580556489544537098224895161733594036679439409478792072376525655586030926634194050201788579066313728710124846861526984085728881814164641842789816727953184165164270623679757445779571974820548473412644930271057352403815072225165660854126145019611866517545113365460475153864398592950813404201206461534983872366669184520337887238705529472870461664675231919094482381015453612419388336255326127101624076063467632988938513148454391691201357018450086360291021069080603192080608856691727230057690128298367875695280579824598034134242451392129591979674425615061162679024485170875043252947597232793777570923501673340393831237686368603199286310993155808591912880840829048402439561048109076049343831906115845219105922078762478037931087033226444801019795856518781065406201698929819202339111925472099309484)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1393940146785308920810550351899193091312129,6277748325639091622793784624462145677854699123080346487312,413466503827186209398770315,170156437308265626176776441907127962255,85080409585208205597351928005153933989,146894947382029598400959818352221932331,170826082215326960148867785659443301218,2476146056419796701823042997097,44195406346878354335731340613895868999239770667802065910778754,124959521148063294170220062669517114276,2476166621737119229586685381541,730398603417151967345841262645245554507149575866436543,89161234822779240484556424068725183831607631858669,2347395473160472574611243158511,511056850794263007569640740054351724492739676249150766434094783254496830057788065401979404728336704208053801474378751]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 746116902705107171569890518018109942634942881073156674214305032677936409861959576331566533400581881687143952434876824835043831445302499631955531656232398340724979620194830640507877064062635116796351338558468805558205174740333340302737513893379217898124353093420436950110725193128175519984132416696336893722190541188703148555562881333462565557903527827988533085463262907946332376576079455668268115149823781768567082094980636487137103614047220153709232554538736640655524304607649784534735352707888608660137719300492455139844289741885154623674949698302670781016687753850217170421694954975845196332806634478688345470086451653253881319306712215986531972093524955220504921648742258652387162851366183469783939445365431619284362689619471763953833517950858593117921207673784021688839553788799051291872261136008941926297447834655487027238052270842263884891651208728544266093844250205000022648121965280514821145772902491018292084528579129579977137581109115179519470318422055212788030350774519720421150341519732527586066611898200693237373884610696452210111989770786584364908321435492352338199290045655830535392103349318397869994988202468862829124089986243731450102909105849804379579112124818758250308212743122611144728555632378623128479833864730295044508080238517863541940979445171819757495584468083470896187217982360856557287626506950274030763499671939424164559119927417401200895706982267034988683611543579816384382294945315809153705169106734755901367941134345146005505273190224635197380366117840352964479690383406611628969826164156424843195939643407877716794466789353878666049670102255874377310759278821689800698839760832558729421264147107458181098593216471956197062848945366428482412719303018489165206879973791047481131621493934088640904428696416395782888132604192310999817481236783209518185966825364735795870378121271287835861656032610369404564565858335927393558923866939962462212211829300808558355805187973344724150925381797580232122855779012518803245425153380302537171070367325738516297899603473611817013157437612870390426576790181788046596014589690910421173123602146650041694829304861366557013101832991105143338226563989273211435988871747265420840715972795318122661516329055697956430985581765813771686174279491655298344035905532186368447333381604478203787514042278728566931368197154156992641136405681247773736497696041386727925721704282363428122943738179029722114229321651781064878689901990363215997393190604692791594342502177203782657566676281364531433355688660036074211071239738525478646791611247390927535397674282571757571625375918329292536393183279651829912472493432740291306690788649780718531355897642163311368495589365721215850300602523265488603617588215664469546065565611397267356415361509631828275578641220378667461692804431958825251124128841537738800)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [658562874002432142729226137232451596942678463181802575,15253847796394445089138191243857053,309502720497254024476380319,26043822270588930328339823767506084,170158709324451066512286611250519624912,696959438189514033754775124410219773971665,25962752060549764298613802255961352,80427705743791370236708110361745607949,1328587319980115457028743721718884634217754,80756351354042616734116493858084809033128604355962,124959521148087469144459146751613095303,23041728526713207425733950033251720,28071815644159003523500868197338507,290168319765250312208403853,661556030292317116286044705716486535379632099806694903,17525893663375895102791295764811257,44581197214440202581346932977806167297029353131519]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 7161102069933471351535829546033717917360613256105903743362204845570116513609030432053725486934706191986665570846880964243996418621926476074002063879574989945354413302540675280513815649379555725721304274723111341517134700692309372547096558392083044438358702087906151294465072216377772554619659627507008178364249895685095643435439472954929639941129831107208361891325293861366388968913777206845514557895867027107138644259609854615154006013790730594659424438236762820012325067955124164304706689928936476413331462026524359839177281765320100464432363052585961305188759466197300293335074255399007436387480073204858098444290348149589320264945292112215107120246268857080114961978400722477939194381784087761840113560621396405321342782682965937317899559244575622600220695169053794560458466243313251734970026444991998745290904571673520118419799699186865126268029801154558651316682206425624829031494660222021919468212868928373581537697480736041263380846064338911753773897696456770778487091923917238600631107960041493406515603308650827486644595580278814755462453098692659763080123210630810823929256009098788386446636421071572891443755813727133127766027962829121523463146058860023338338323142957505056040594711143689520148812866988610526655252016814454066608823100853007405883229609995613075092793071348482692505907018358230198675380025390784223523965462944949394893256659279730284753521789318334520103145990141500407052557360714368152662130722425648851979823783585061228967335247867230901244501201665487836162374793838275576740796775729218718758456218200905552662463968626889824153905399177196896246520913093516553109513463781023850826433394864273259982876056005047839302843872186278557224454885058588512601258623957001373620088284856108793828087830093907179221852787573540978967398762680530214865842845292089023278398550026514833115273599856044594312395016219615095733751462269266857493323642227022149907442706992203559633128293179484219170056406584944669470543046328941847945535323025781454334023111010215759168237859275253895968070391985379834015672497486341989303332457386090481994975899351494195539673735690478650816889566039468479714908893651930238197600143512349118608568264893417820692411879406714775726149451429564921337821682425838794766703190032817219432359104150634086591470653498914347046392934788592274317381131468430984898881776500043409759749354354026079544316919453102302333495545719103932626873700806187533582556901139168680772451738592400577997739519438992717575684719429114280389108727212867876482133282649329009982206941332043472492895398928506958585427232823531553994621179448210614543515684931582442484149236834349456350164943377642985146748975243040468932456163945441997300622105674970341442663439424851776887847503515777100443164352951071247000222502947114089715582244413)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [696962762476705602483554040788497892036242,2416744297419720032792772628247,14929616460539101757840987073040238,1203363408953586470099039284231754383904646,528176061775895057657207426401103677902792,8631865033630675902502948281009372274951724338316032233422,8386082084973276295648310754691066999643852794,4583613879313434546539065385844591895035592446072843130504330393309183]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 7354648095852388679860684249325821581817972978852004320607060037888898237789747353736930760984519970122194390561083652696014520814224462616943813131045360112417281565471716502275468232090160101508704789558554318108759286617214430599012532389882697218091250447885240640785804830647937848195325598798751871208244021944774775562406943040357893437379912985062698658708595892603933672571421526173812128344057997254831123257631682754622719428013145074971381015976266384278964019702885338723959377667732397175521539826810307956704956545093703650556619444085660626303926364076594156125489295905300575579508617159731242601999080053841223974909967383792772145180950423598903496040092217040686691088070008133072739770438343937140612683156623408656306393766000568111244377060500009046973536142579739241609515745463456968515456297388569790159189303934993417024731457694354300665701376663865417055979780126679724111917044204318393679494508567358694057692975260443493406191675600303134513525506715162034642172053465005886515770083626163427502520223247894014189475919914088998124194646479888655977087340867841509102586196019376322691401130934614410416382928181673377106480383708495128200720598053431676733144650527843181787540630558014008294420758110656369931281053318610584831777615643796591925960904326942385963200914772673113531544349548919293009668309971422005833988611000019736136681773293205570726568001600599069795368796911623512213012670325117264387421417057866312596371980190436229305858679199222291206075369008462957263887542143058272183308054385389689816841072899073144787291288292355808343429087715112966089380089607990598169043101915414958142295832680446959536285878951233388929665647735392568029793139341045840077838534914130492393840372178576580453548061140124068816997887282474629054566209370165842579122447327940301527615566326205077255001832471382866032345720970226946958730271030381121035512276992876646502104299951419848869101749205206565946326310909931980466126093773319036877912847467267078069051598077135504956768940037193878027797082785792135936277069715114730909469071938911641379353303485616698602065623402689968331401047753925996387883636845350674164564708552575097778328099801860591157800887493619525581777029049394644227982815312627032822205130201785123324574190538739488412220038289605788240539100717254221304909975362049392372388986662666763126845032689878429733539818452329495979410716591169951975098181464443739057296989197395996470395406954740231159425546897435292073705329884606233162342458604290875898921087831064362598806789136891153462691335287711267123270231294251025868364212898578968486871330802476697637685461792898881607677580523945083456389023679833824826108749616723585902799343258161556738025534414707425697829222182882672975693078196731390594215718250492207072)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3169281252668854065075506696228,3426921487423573581956763275305,1822462939316628268801447448732,124959521148063292546672353021988196573,3367337156567640561909209125086,372361697398332771928035648,8385755395289649624751604195113474447635009936,297422907826676220648247697,1023691660763339391558631683922247509889478,7870436635252478714233146145657289,68697223251821577045983921742751957818835026465263,1393962747312368103486363919550352646754803,1361291648915732924105908077218192895660539,20609364684464610683274729332888060,1366737500395900064955570078651694046269951]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 320658106441224105215099487020543175187554027020212802190952540110275713617626233621183984781860285539100617187425268912484485783969082358749585439347912955535832377231058824761509379286300025283080553273013803444477043082551833263636675748696790905704747463266959696874327446115849593320841419095843919995550502741566434396624894437161853903712316557012811652232460721778398307311917818035772010628980430092646679528144235479303917757195929368769493881351308938348343410703154864519041214673118212472495006037903874491479824999777478009706071092955061967121517874633040265980182427834655068122110698315624983046776549480464467295953367405195822277016592840530796977686469412537728231759705996436722920550112487796830281013423784445845786295719515727407241041257872242685238869202255887700537788615921278900463895247263769156281773939694306941134795389631674570223893578617817387587111390242808425034562188435048395970956229205285885143171232137830447980225901555564627162663586573879152990730333334283515005527839725533672652293304852875562775461736493234845985102913081096666502562481457557755867901179744677657822233999499246350644820511281951709810912655616617118036601028889691769440065167786115692084478227675927110906729752058144809589222876617271855441569052048147082072590121571095743667933488740281944106066823278381304684780718880664791318642843075833747506803880654835889333735748357386807225173769938981065053585815185784144228362433604505681895767154582043974343863921864201042277528694222238767604118636466913332849855291470264913743370963311080391481999148058563061657129681485501396952309827549396195147330987561591370055449339083642790110581780301106894647297773255866883068054966041459370463156935588569024079013947852422347244512613060987282696342965335540933442817115958573180017287659517392589145759568624982560572424151441955638513484835484481911222899740938101723748068203575971373188165505818450184787309917302706193122361387264448213172746751551503322895188677439756069610678870389365385655870937622320605868609523616168633995605454645561912759996192182067718610880338148169685301059602536793953629812649299557843879801585532986223757068583642803150059623070599424304627540074409517418085794982531473723599221560386755930634473533903499123205224411002405304570758660188463815128714346007235718060347567142480463525587959989447846524965223317309647509363951146025319318137620247612128262620681832644623687726182324611796673807873886531287229418704017448305360923392595011795235139764902062877111329232819095948872380634054076693535295014950947397178523251241933669967169946819459126431055214635792012353179306743065085261584439753526408292110404742065853393282044153341944419581889574199180124570314443628793714896383031782591994002863156127023262836610649119597628806026902979767716075532)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [5174273840196140836226926284777545526443922018,2971342618559463272347054002787,80426164161805950754361637457382789779,226643759073511432396268382818698678939,226643759073511432396268382818699203234,124959521148063292546672381609290519287,411049094909814719541859066,124959521148087473276908165611716891390,84775302314626070903693676666476343354052204843906,1023668397244934492542340060071316555584446,309517479477894423047984063,2535528496811518127579297665985,68698784440101079413950961701691423177723800736735,2545354642331300693800995967969,164426604124689724598932450,37767556152984039298269275867438073878503508808931617073157119]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 39347041890497401714456416518695158302894864447400509999837041196163274015233096094526868665187357998255417126490433328487718342723455062607440787376627261155659222922100456154836536111265547385405181895666408394025058107500434894703533077476925214562643824890607794563140656199431547703648719058416298884568569705551570916276533728588830693361201197686506143728814122213157765395416056239444845284393186788143673669738663560326021584695802113059719211627301140071314107297721245808170783803418965994940541716855987302215509586982904275539447149797465400993863112314208780732766148195482858278318379690590493475328036907141427727086548404035348112899955639109928499370644322364626593123531985061739617825392014621065195190339220311117147696033279511171232292626414014432844694152144662891150884095989611609821531777721032206015267516476882651701409000194432725243079651860273469953638118875535749465716564951880313874873965753693744267955763083450129093543514811018896718255247286825120009216060068594379385721463578819366832396675057943381057545735916301137390217032451091944705689223410249745486154532944509421924170039250860686527728865269160669506190234367023712807622953947419055756149556483350102812666991699108525322659490486105730326398771294432711315295067958033928937700786137199646742076922392452550728731494868117316899686797519140396137426853521989660083291869536567954227061907661812547191364155656830477974929276156027137636336084130312328842022170101966321003081666585799752606543293549072673441088544251093143158293840119483666899342881377157125190962829176638325973754668703758544442458329549808280448409403406950259029569874358189663190974230275152627023308615863350253981004212723459515028955114764978914612321581881826894518289295926026101112325800553432721066262114084851789050474226796702153226284186658927567437380606795983829065083234987951123518986623068331231546922079060909909072006986875670598429667266872934898923115294905640032715657702260807960800205740916157973437096130605168339457160647676833701897028551585123648518578227575605242017043096828859117983918193308999136741007555822823532195295798891847610056189298716805693876964206681229505969208159001676561062892774741323720758333495178104704038522493002260899660440845237470644331175560580501140543733317317105033855183047382464125574388210262891978756916561066669412657286817439613007595909315103639902616874811770667632948641497602560099416790291520862473885004102778893513172848927766849662857416260966445092183249185659895237077198086412059570657386514921935438027742710879741224728653854779038930255458612305416610304976010162932351054334683638718633792829732012955628469192802524144223877577718050128623721092300277160861873054834081682758423345100468823657050648592822506707607309686678903166578268716599380)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [309521021252756572595967012,15165900693756800986149084902777817961585071142,37766084873454265901405958557793563899838625978248132001682481,51626023593883235433674550923107893112871362508955120067826750,4129908220029547036099201356889,15253847796394444890951213088789640,309521907705419173803250829,25151049593384300097446884882044047,1361292980740154436856518908881986309117075,19960307782193435074550717135803546,631628548027845799785976246170498867287198,162181069085939107386272733036974855367,49016220467673933668952038168243380847492792210744497639412951,85077650652576841964038427477195674914,307102580200655588099773734,37488053876033194186023,1862084279737353094079096837423,222460652141129844488426800,309521021829358071516583217,2535596206102581858116599207219,1023668397245132581084431692715379494540747,166828174744599079593756856343679620558,10385792160307066378863977521894865,68697223251808283548932919379330512847625993737697,103779194371741544078773043729241157710819042416099,166828174744599076642277804550151362022,3828723851892216994583939244737950006461020361546509606666526144484847,3370394884115966102389709847895953014439426605271353130230082907723258,3828776510448703559796358518426526067770617269013006727168814777718271]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 39112976499582606677743424700878210488575802094567946708334320934643038517302774657019060195648798288945981128040163644956627102243198186638027850627960846985007091645893577437905124169980182406390207944056671665901220896783727085145746026002486675463890525634367612240045650610151758305165085125838718198370340521269880037878709470290259351657167964914640296660302262808767079740585572587669136284313977569340053976431937529525484006298976395205687798555141072090695968309792483001610721166245079146597649826444190674521301182343759978432968497300999056040302862485975524651048890780166281569343499746801251506570714014819078907168942312231497103287633862659952991449610587435864486906817576367689516129957203198782268814215530849491845709196584971522854161369997790331309452253851889053223265385767833016089346023958109551919236481845756032369065435785194935595657261312004454553505157129021185223037757277225072875665675850207408476892076204810797701329542460556035929765037381603230475574149040606519938097385017437497816088227079712383752099754135163990418208687078563850527940524998574818764521937145496992160599015776657865916841093650792956299889359487324229722327376588045968055832229400116564029662358825076793726669553785927234518056081722146722943370642170879622325065441700682584022094378596127828150418757765108336741429457941308701423246320681076057728965449276147488777863000117691805963860005881126703782027404488423525511324354426451772844881127818853568309561018138630395536585823117811183590354797451365043620088408515128249380438741502867582062968985126236023270355057036422880432179400266450552637476612610203593007631028029011578676152955784916506663346558038748605913977894160097264270320120656608241338377109975241608154793358929768908361755515133852554523566467630868849290516160443711715413619940983276381146195038006657078446497134291848796517900160505561609441037096189561366471629207505369739587599782287361936362543900843058093708855685998494652983979016112402899939456194422024620536897748105961504454632484179905296795020524935837939625976473153901768684325862434700246823689721492255940813135052382296577354499345450480585003670968952989973882077908822983948768786893217820055255421915574353554047917203380300418190892147114917936280972260330974771973057375763120106671341370534828151211530453844102951373239291039443569187906311499041962305573208408530343436638900925078785786430724763368583986757614861715954032026078166820963682827981044449334517732632337112131563618746036861228229821212488446029218636155792155004235830927854176413864171929186538576246834138107943777516703649468714740496317043746472751346572097144031042635801458683678229771783662097706443567376760208233600581111568025290117850823253587594602453400287674547972511877102863099782114357229043432858530561981519657487406904522464688565243295051100789)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [28272842459328313393620325569033433943961663908553172316922186034380953354,4149729763782875242795613083570,1023668397244934492542339988029119975970739,79098477698488855743814094301329774518,6277664493905040539509941455428874719605593419815798495176,68696108198214804379255192205765660781451789785062,2416686253040121621188981741546,49016220467681607400019905741833488619124228378145404194805759]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2275427545077541668156905782081323879185737206739601357849654312332201299567644699666234703664488096648508636660351161598112287506005664980522622397313854099363516710922062079094283651112846517847452003859253839005673186859482639518469205914750668093910574834254526137367931561460439457198540773973746036312827751504848649445431207961743024693498483782790072426147272766694687623416728186009633992005227502745211976345660225311913387653168316724782353296883367667167570142987681496914432839111527823316596301368920493725602066034273267225975116246859232510359114512211768794102820435628380389481265597258376716106798369185214803864558317555829806401370102408656282716223980472068536942462580603724041598740773732600712637099731419861214955901556463422274645407962960640805865415529313570927181151203480829448094262838766855642942261641067877413378259565846914954346997275698231395435459752744092505386826753051795114107549539156519522011340596182312138774304127000658725482497260326589488753799081807503021919971431451824287416690470013792999658880965091868489442881681904590740273674843931003135293500885284304435922241420014508038477955644481005135651279671355559305489027565988539649151800790702638638305153630160199977473104242177271715889520944791666405940120522655156123104860690924827243461615927878014059135573467852372395696931220128916343865183337131388708063128271431120068071697223304090497392531241212038801759611490027889513517190883558707731277877757200990877387019336865200640477211081325849145382080563601120451705927732324883937655292312017679610810135393956992485301556896633831438454221019628370192121962810889295828885139950791029428030195414484575084768543166598133765777525354766651005192765989815211276816807083830923659248698393896562280667638085809676357096973524130016510889517741712641919633656745107041602029957595555937807070268907314546105064544694802428230401063396392532991790615308475988303758631690698984103075278506309133985696839996957840398244021989914706948855862134324025341952891452032586637820922953279416724554521380280174350013686455461465855540748151626545804793947097651634855463428061201915796295456111005764278493582419983705152721955944012892477135181076265730778050454647425159985278461051927605317525257446290376576919512941493715880795350573902526856376047494358108601419233022346287745062175556283700461103115019975268572405134700128282147842999963861836008323654538118347629879049086751021473458403831415955048889095465847837429787510175516500838943229905753688755820469987337835857705785988948613526917666491201351482540845781947538065160678156025511813407714891325039379698814499294820215984431934925804157287624788901525173767213431758953336485513466204116600617739134712656469846731267610675436453618521361014853220)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [68696108198214804379255203086540903294870781483010,229722176881060534745257987,124959521148063292546672361818081777735,25713975975730066269742780170534074360082332711697213043660963,25962752021863252501098548272355552,89159985959270051286928415168853780856087562705125,1128510921842445322150570726809426940041349713850161387,222468621566915249094482159,124959521148063292546672361819960957172,302259201581102276361804089,68696331222014300435155187972738934795681263311165,383169197164537988680323228143845306140195195405883726,124959521148063292546672361818081384811,234616206054384351327128756942598199691,124959521148063292546672381612243999222,4610225546227581505014761964503578082552856797580786293247]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1472556349207241356744397752395383861345274330686313144065925477196751529123250099539374992851594897955471609321995001159834342023501788469190717979883837070443182606616098530752454908549921289147685145043774835263478568425512826872470014861352289417933675793744017097999568148737720040155961645912403661217964346225732091170625760838954078618358228637409133308715564854040006786793298606229182208932751424357638182306839871273050479976970910208175842895156623119932299886576497348363720464932456259074216818079962522044458721103140521695115994099897608648279036265892483898760232331440048158430879176858900576182415461113307987208808392325784711261438193168304486317045048786851518849830495639485503988667937507888245111925718256856569739525185345552976722042426930082751593785026940027235762491925700432294683942311007010621430289451231003515593846178734969647938686588209898679548379557746570237733763834209538803322118470338329353053512160173742363670858118019244621586561879906918942778751834976216240003775984535898244176279236053451102704247841264525803073777545886566732300326421723718703440437132337853433254260353325646980818168393596097308357453372187597112435918472316186748335084515825467179734603109655661742167553464965236434080998689320275821606828297735108098744214348663702298385258993338526462110690694705491346550697881035882552897559883353588754469870207740015427386479659176437757128795065771544320171657575921107996533607089504246089516447563180992133941973540071772013497145620141017589812044924592605764371068642646756675235376281275041787083731687364979293132452269845424710899791482803732302827908857034267840925660691290237392636594543957725004743054375914046039955788847593328989584636243170303640451451969428226949207177819911870000513905720525673849132209686791089297749420881868487048487555351027460818953694322381819762064689720802610209150246837965743610267856375620989289513753937436439937093040212419542020137603636085156368947329588907201080218940049324499062756666719654486338474756428983202151013438054306164932795251842657156610229178037719813492713869931461574023983416202432335828226377601826003913312495967865897717483197845687705637859878661105199033678570199659040555770999207273218879459067117600250742926841210430165041207514173110309183969823836255739751664740819593508765290076948386125393070371566490359860937743553102666672397097264439805057852882117069405239987004292738404179903529639785264436735396272129211820723024371404707155369547648592773711754814837757227063866292675407878207460423252337761067435416305399044506330314957550631060545038011959912818934607219348053212656180918706188968437085745724711077073956293693480291982701744433952350188617146521718802441748273984743323400870970421277306799090176513041637557159945051267070434934376098587189903901188)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [309512754877472190491417093,3451274714273966148642838186530203729177367294066598174846527757670946,15165900693756800986149085640647580909967137328,2476175089825973003742321793659,1862041967333306261102443027083,10385554469774746913759484200147600,1393958755977784754138783464299114561198739,28272087574238208753014921905752518822664838854889380148658692053810174612,20609404303383342395664284370328215,1393940146785556508817078775978911127591581,1862011739317226873386148158116,11775817133221413953223397603161352117281938085,31878207808685253286566,27155841325824199056039,227304325205736502773570216,302266286319908840495143593,309522644602202283405171370,227296354987194413615438512,297431761831569602573523633,309521022117447701052676786,303475211707177905442413235,227305210901609636278065844,454574999820961199659211446,418302649899564488285149879,3367343201196612492469042043576,2773090875319447709643302394553,3050424500902070359214671944378,3367343200311222857509907356347,2337511292707806273898528398012,3050507925786769825484184902333,2377130215865602325240862890686,2812717046425161880693453150911,309521906696472111460539072,2515779500857698291799704099523,2515784336560472206402930367172,25070326067006705085971742876916421,20852614968550833735574727190403782,112544011829871491524797068360315220905474138987207,9817587571283558409349345208752841,27666474496274118449850639220103882,9655338201605126082661581664705227,10385554468561983666976570370611916,62480856071776939824895220023915403982,37782318835974060825299,14168720933606359194325,105189091083351336613108466,862025169787635,870821262809844,114095872757,112484801270,116243094263,855428100020984,881816379087610,18301332060061741898495,22728622695355737922304,1862011740645987007620988951297,379616137759744881664645890,372361697308260779380497156,374779844185476006260038406,413466946621105970512452359,10385554468565378372295882089356041,77103094192136193852872987109455715086,22717170354138705659981423488686867,27666078297429713243424552802474772,186106929581523760468986901426573466390,27585225980556744479268970288831257,1393958758573992585181432435810809997450011,31878135707108065434397,4288364540335078647493602990878,957917869871992644584979330826565202694512481267374886,588077057359960821147004022055714559384369,309516887957052179474570035,30505942512520507732440383404956468,309384789038294427614156007182089406812753701650589984776447253301,2535528502123531816688930151222,10080960498133086802464796248154403536308198200,309502720497221039396019002,2535528496221222244641817254717,5397422868255521418805795446584938993048771391,168832240053316340906146524083964861248,8385891510232207283417816410883158876380486467,2783014949586723919726635146053,682922157986193132387231137537606335898539089874770874892471524170,5174273840196140836217253845094856379652004683,631625224633317973170460694487459376159564,4215833299620649805,1020712748953812607229567460150998492301813704987269974,309517478252853749068028766,265981390919109371695749983,220660610212471451839665719424819583840,10080960498133086802464796248154403536308198242,21252198551937204509540,1023668397245142490651588917344140168452965,152338674418424285179173734,153098006029362289773001891876872226947936019307374,1007315569177674233165269572414211382762357,17710603882151261395832,2535567196015630295672784575355,365207340926676709964329107287148805263790220012837766,3089876217726558615160391935852239370737136809954285083536,1109322436390870646736185482130,696978715159895089184099233395771433048979,229713616150447337394428821,2436527156283789456055804386199,2535528502123531816688392887194,24499870344023634631581,33670067738959145470452079007161247,1023678368483381542401526193526107863800746,20771366435904807842721595424398286,34683842439695704415185,92815791949851245944825798159400879390870794951634,309384789136383122791758861402000066292461800881739364390509796331,1851293599628629846445542733343374245682157,1125495110046660732665600023243676120577644392939936753,309384789136383122791758861401999985192564170363397160931672611831,8337506152607605098220096551768818784538768337386465025018,1303850249531794544254081318783515100653837476107707828978891685366108247245569017169799076863]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 5818415245279052941480584793594674793703055063836030792067463356319029197646868336619556739586369671214026806391784777344039491918964718374690737118460983031643857128309540342877353665413559586230331528761534894292605302422862534583780335594669862275289730492272590707495681719986851530113797381135579252712836248551543120987574251495818780358770701782736686612380505661608885925893675150801360588219105519949959738408417083798446201275288270852064940922512105071209328840465947202623651531056451290454306626914347163785695449232203924931708674510574181216768834682453475576509731099144823671974920192326400197948153849188888420572978746264067305238740888067652534274073287705620230484924811106726438511659465595105571821834695010362520942298432577947195950377081840376007316130367562939409590466142178121137110356837461780904896456515125521326896268945840934087057739053858470210399666682251398689181870811510593647891381404806872387372085874390681755256711514366451042595065044141101101015065003859835886420298066316898292904361241498703962429699193868144175502923306110199331669395778244810826680962367757306673000923111709430696613197759981348703836486116247086326365587757550186133554718978706572790456848158872820001708255481342883472994079116871970035777836824415155598839923212137497245138900158899526063243046196311191468196358139421766123547054008340380327283161021528228769041950403809053950157068965348389101218367645093758397296103804602032277760717895368959997908363963259200586587575957836537929831985551179305419451856026765341269894364656413358991868033204499524901978680792855878650016753598966821905057917311650364129600394013026368712857371392392735178098559023582766182070692531175941732872445677381296779912628565986359328419722065458759453700178572673577487653910315293507786671108781509585585669965059300042953380693600139206729618407081414722894738957350842295089611659948513505269638494275844204396311428613317540871884940240166189697700893569793907738475207407654974720658146351396116276171226535299260876794591016648214774487522600966417757177347332390132493845070536179493673240088887399615685345138495796011939112614346377563073359921571092356482048661388197330945586670632742661542730214740361397292820898001195591597540920577229617702113424695481010473064906267216506243545314259780844931763458985295220257800020733271511306067918685581563309947640562542067290577246908622095194307997558740935460516182458437083605439349489698984227787786004363448841288432809493101047702893340836113561572824441991425178800368844762539131848220532517492654885207152912574342211543841795565213257399740371989909417625970240512689510090635992831271195019257588248696864711385863290769994652193775876101960477155819313436730073111032811350720942593410407299638886714160164147996054307718776174981206549981930489098516627162151029926611267897282966490742306250210246266926762174250008674155583142425469125945627576009927037413921479093460792902079447313027756651119452547073127680797869161792121001683669755107006195688887922515267945117907189274690891617143786077533573967148601758327272632598384331726026986146584413761564527781788616955686991798992862036902764257298537217651935231633974135338104697907128897455496103123370508)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [20771604178436877699864846056840255,2515784336558706731577326722112,11419179460541601793821230362647777417438190682,2179035624865443179908173945996,309516887957052173031595150,2476175088940403068671199960230,2476107374925819865585897364649,309521021252756574208613546,14168630855015668145351,124237497126172895827834736573158801629958743973077,309521020099782291432561898,2535596196657416538014838873324,4610192612384132053365383556708595004549626756659885694213,18301332060071407607047,37045259727572588191077,8385891512890906812455698313988727063630994791,1023668397245132581084431710758365306314088,86176662816000737657903964981858772688228412253013212333235565,20365718243840629303802972866633074,17850382535493207326167666670984563,20609305233116478279831229138525556,1023668397569690748825739099341798396845528,137389539800617765217968733492335562138434042486233,709446515944376145769253846050582340787134064706739678,162183665868222690610098424171349597664,124237497126172895827834736572568433755398192651747,68697223273602308688766705705208685923483467537912,1393345221068714510769933808348840476834486607812038107868425659750210471524621823]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 4564153619772101550095501016511717630447976262173752023568595805947332293336456274520347883644535161125066259427928374815216983745184542745836752354821977232420415974892677471385252610930417849729461696851170824525680667432574969485037091881425398515575825097081344172131680360568994617804093755219017497704836355520934853053132653345928360744694458101745696307455701800794665880708124079781654829054662775079879512139915791519436322762976705414279639083595037137395237188215254591521232238053127107585410393805002508485484402833011684337890076452185885873418444074815588669133895622637039229986759507829041530357197559006592341242458828874185101293770862534249253859996215355360285683342731748881394499278701268472142839639848121800160875083441655822434327869031981343232441327817458130601427157934273722435845680245838848782662776967637919120573768321866267089063796635378836589770150189267044957840904416345512238650711260925552758353852602474709638735327998331897936344175183462115994515002770724700281360990988604114736373729025730597307717235761847010676506110345105593083230456294341358154123812474082909577954746456762090972214101359883579635545520728231490058951264342469962104426173329266045285846721020209704615458234379481839703944667780389153080521714621487281240531166818119398658511332206456719221161588885739973717776455270552030685183097468675737192589184420489049654304564575680806796833403800780185209119357956636118392065019930429816239752878484878055253180217347290837035866036973624552129355434170954555476629127380848717621942612980449916777278711710772288847792332353378157810609547224381487195162154306303611286666629318429067149780094491407363993744804632718027556296025619243372512486311208130121522522851322235696438838777408724082006987426427381317392556364205123643202930715027684260341304913505524915374519132934909667773690657997146577680017324563067727744806453986772207061592163837851316674158901813018168523726626210846556387438376340571937273544102797729932762592827558774646826202272898221848318482448841725032036734094928718558530559199124279551443485104338827882401242275503690311949799137910510361424109199015730014634539516550537161571475199028702944943695784365916413353795228237120099039095436749722543632812401994119487128736306354353381162981259389859535300869184424360902069478680094648738403237651090121137908346411432370519839686210968143473003099083990054004794860022787672221711888305983086571527020090479915103242745458169820788897261414770042613240485261071811671248985030342127901312281422199196657540091485400226400395281006584716931833146255659007205322917188045485518458984845726306354265375360270480913792367250849953126051500909778057710451894361550825248590023504003877294362163632260626699950051274039668563882768622384272286445465676094521056427711300955375555773631744990992957717403397704028)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [220660610261997516629687995773389561367,14808985244980596694716042502350937868525821464,44396273665268452173970583265079319027126249704947308592520786,454574999821002989960453737,1023668397245142490651588917324344395751024,75732938856859332104103215722506639207703558681689215543434911,1023668397569690774213771607059369771327248,1053659381568572192428348595762741259777559760944815892,22717259485820206041781312068149014,2476175088940403068676568276811,37766697892624891982181128470147613819201419001223944090738575,562767653057350109455306982555714436168765999670550420,401550522397001782374652858519115285346282881852990156791556530077,8385891512890906614369574369431480804190347191,297427629760905881284534224,2534480192605250538911087098975920498486590454815742573137376115056635,748369229289367006671694649472234173419222984809701375]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 987285663193264101454294269413098758069712373325833050961964213206623356942983495346143363402228175662569222725417493247141817380201571697099029736915616648089879046070276939605035117203344651239963543116972645120893265296488096259137238480401534889787280396242950114520880231602190109311954070222440204912436378957203427855148496530169809573606175256909508203008209997980475341186635632781795986208545021798583860400285170474619904165059012268756261376736625437470106575474120506671141579271924474420606166189164224126336057564626381167602798106453425166362840845044844265727314285817604911260047224349339520131397969377586820200527382450310065043351127370511585332958801777916472974843787616913173790774521781616312140937197672859858069282039298065547668117856114812027354944997040156894707838770008757801885241253292143476606158804580166721841506809419834700397931143792244804278283887806352721948935499987256494573187212495337457089270668345776322490155244409174118958215871649770147458399483575315072230257447851521742893486058610932769269245637820268584754626544963767331176430582491560603992907437221370310061553775635382961945618520949554748081029836449354793456771924679056301241416960729437101493652723091419284818574368477057622690936096549290822852113618686223055318656549049032409119422743728928807325993208492776913538641357853322287816303464305028173029255964464546554283435898349874352400214474451921109796430499023072206616083132577730255655318791743924150230520979246072839174390354976886089832511599923996335376368260892172264865158880110400092310243446658726554012648541097512127084955648652304352538240839250293630417213435724145703956574348662008120248770030768230286230158599299679517377546987347476279814134183256811397100512549084255891995556937019452237321026866875160781271475015275697330864040298489230904549983362763098730131338683149817791557111689193958663879976621290450760676589912677122294524149538508681181059920554500101495788264490090187366879739130075049756184797048487189244591256813463810345974466734623109899292802852764559216625012820248299274286684845122044154323747117115337859279165515601970541266760031871617183301258934782244242610583094065546937906008603743034013928249099914958302627577343512945154195498595385333362303694078222153758259396542421984260294736357726407674448008770715375109973277349025243862207317207331549526062177333901990320094362596994335251471255792644486375398886114180539136990487496655165699938073698908588220162172066170945172837090733713716768620483037576104556705636117444388623110649621400829801371421281462241442743693167117166071622977513508669776365308472885319209760861856289872843670100709826099087867621916570606167589385370429455419671897656566075583468476167567741233841342715269040587589950183081518538898770948548360864161192984099422244)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [411048357058066173695516888,3367308141019678114718908309721,8385891510232126104258174193413370322661335354,1023691660763339415739361919715051130249536,51426627608900072949309034734981131401431479923214162300920149,124959521187706390237318766539862106494,10385554468565230546141713280196991,20771604178434958806135621406581120,124959521187706390237318777534978384356,18011631508169524017221887180169706,8385891512890906822359218628794195615691989500,225987988483514408566067381106676916735]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 833945500865690494247710394824177347665223748102683437681508897324299243744377107543979811455602124405657939111688192177751840269651154083085982170772709274335842986532911189897677310521561451411824676153965530117620492976605623402026319653484056175439724132662066411122807855637702705998064182278927667597617251881656482662867166905924851143427248803972808347451741365564823843680305555947369858765574695337545335277272318960871838829006287391428979038713512322950420359235386897473423572927495870935769509897899487909120429688488586859610519196680554510428934252546427193250596056170150711323641257038086281202446223181715625784297880678038245344449851505471212074520742038068770789775765511304138243214145076112594976726128049022211517611448204489232324102820837701230323232791274564518165380351011563750819857739700246430555949835621292367236847379748867950096824375707285652954939058455469075752240359200450947662210817153852356213133238216468267448975472641972213674497170662954728604998276104011661907545997524350796887582055507183379211887942500810854330345632167461370134652001682056517497448382457886209317978822249490149204227163376275722556616700878372599195817167222673075806597737085813686114739360265463266323657713393803505120789544697440833150885482249659579504586356232512334068114674599008944867952145705522408708599703380574969368361100357655573595465597429067426335850874936963848887201735251937670515447536613446842670869690917501166261369007098319919839036105088119540513802418993662729366762329415745075971194166900566333009699735986784005460004259001530698813972220064687517230581663641284746279478343016831615448155261998033902982029695716482559395423854361625349861596885744959383134891823654856228620669100747968351347470165473135903330548989219150162681822228880250529870912923495657233915023437774071992233986493510334476727484451492968118577305090381294026584615715456400844256516553312050636754748223326077485088561172172666913039417467697786030790896420311636696311326379466966267917198016832406978348971379161998943156415834070512974185121582532657166148320282162901191180736648031530084281672355105303861581956009073445416486487481962084907056741427370601883272001568266727740315661085875879153840637044946184199585806171701425474490717254575421591678751516943473614092041651847870456854952995852335323024143750760262870513301231741791953977416782555027062406838332376044427903618586550748167402058011869407129541698508045643507043932215533810252418901841644798361121039120096256214962427007908736182957517202834587560316181106324540486355456995582986254497904495960640961189491525121041123524762793285492551342778231817180537504455366614863094829394902139104899759846885181314751050067987518409517272699518571842869785675428824482436262740282943139227681998869460253760)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [227296355059324585891258897,15253847801233690214516449919558357,113278865952967753362321869251572585834617894494935,15165710098409777322733732491696543434311361240,3050424500902124420003460702938,19797454201050106868176987202806493,3109815400085126236027799659231,309521021829358071515538144,222460652141129842339635938,51427461487039099541957109433359487357428719379388311950254823,1176140819599911417200780711732984521974504,1822444807495225248437230133998,229802537301265179869234314881165091260724926191590743869273617453301315166965,124957492867445320660596733360147849975,8385891512890906812455698462085099409105511330,8385891512890906812455698462085123598361322417,309521021180690181391147955,766339125169064959155268676327304191000837180518851508,93546988576526330472468279398673615997103325864885,68697223273602308607637081802139580583094168347608,19960198792695093591354859830174682,730398603417173761370007392194822437653092015048254438,2534480192605250538911087098975921163181717985688285436467936764912639]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 2546964755589934841845309726636633034841414794908765556850360601181316126005049628208891111446574066851585484011183041108747322037767813910343876740432469680117977279928656227370291584969128365309544024655360269890510179591436131643544202052672474519929911815534609849701835480767133858228926494637393084021307845211846594661562184130235825997599647352438982668216054172355199188238054854541396903895287094581067965959885620197151279363927012643738853549983298457567471793190824374103951617580373308164387006020524400408155373602222668709737755558934467498158425666220770610797003915132259003787930543670384309568551889378446363806673832349546472683526782845862695741016788448397293008876705977926624647177909045252278775922670269096082180495203488169057489869155519604575247136289107842705900368606356540813040930196436076665329920859239427522773344745173370359660841421698162896371242968851726308091863276246868770132626356841096384633160791184910342953202379186131710063536011899326269305367744932604401535136911051950244304944797436242539233500010156300573813162261367584926886831082104031097099882586149688526573106158404012666729104822414531690359787603614956673546490858938548178457386597435043335144379190224088716670206496388060407499987866885741458200911307187171743511990393720947239681362745847682397652073690527476562677006289951294659353587011980294253407298942182170910757397453398309682677469408966237241874865315847066769940527257859299673781623341480363429857737815459661729017430357743843174392377710181740288517883457538611779224488109420140271078255050745041970357735252017139343756890436701009247308245653273190690867399672203599594496820386460461936406308020526583625627960839196378894182657176120387077675831009709678396251999959566521606326249772877736764026458129507985248286648292801462603924781584312235651654798560239192510833919231219064466353195202905555319315365432242214533865787848541354887701767799392972417295902485482481406785271734177662935370579600681053427074321048452525846702367413445956631412200796267542675121078169320961897132622528938718311704257545228627587294886568684482373459273525941132673395988350637336019740885017463681731104957277856328948206924562379984935544941538476267915469702690496525473048555376090433890128949521786847977934253710898267631476079375475858011690523609526882308583551013176805509767152932442291718711611021437141121560973471343145927982347357081680508801906156920847142156347149256285956795567142572563461826811070004653259911558669233367258756923693764676669811253250436816861221045162498901167431023130168194737194451181954580160676735211556684494118397503088448187208167395138011271558507279902951794379615239641874438131638125562646674922789885826526461232212059295053259662714086239567912639193178165471877124780329321509836217094839503037714477794922366762155531260094562371456503962169)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [411056768845427980923724975,15253847801233690214542845983253878,149924512308175746752079265,15253847801233690214516446966605255,15253847801233690214516449114252749,446024728609033900761262651591018584295939679871329742,15253847801233690574837413242660341,5983425359193309030845299919179490426541407510067126494719]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1796412558235275547901190221458833162947944963860686396456365000100077760770063947774373432740966582376046842635882324454017381974664425115900642788410175318804747909501980418572677949122838310371961977032219794940962223566188876699884652647723757537083340626132450303567368295228566314481559398175592870417840692848061061542196794963488999000473010837076146420834892171758597818739317587655978892618409996304354506251538914193263938703839616260428607570476710911479019151893722726415593851788659027836680516956161650843861644459625835883526967880394970521942925054672826940149904725165129582913881832135519260386936449115380135577537888493551391593317403887224645663096612869055337185034180716574235699835009763303965223646690714296339534656717597862084201586778369057280984365018777886316126867566891403421200171683343599623410817402059288643046825741797412643178587061698670037660741568678432475438089215483106195603953307252091113366738663290158459210592681557639766920580781305607404612697566562387922085999002339719045098188702501804946915378236467046119253169332461261810149666136859101797933865192306684989365325581908552290129316699601309294981623343725125575696279380649913321910022511825379470269592078712794878758326874065490889284621296692764855675097404702003798633379102410365673543284031508020238467668977154762465321632318039011347292282869641560189961887269201095853372620453209595947298911989093826662480642489384777943024602228329564552684733540790667226839984312435109075554388674094752005715535434755480283412813601443128184646185614530157529476055020036276459402551513077485178840288166063471931789771444614975742252017084979670243144557407425588053560242703196055198841207611229297865476710490429435905506531829336819699323297140018805362452019592857037525960758822052207387762820270956894332426848670074883369691787126874593071097447546909082884254366472653468882435234727788769437580299237625058520672667160963851504130682722577870169129952967281933731682846524073545743651962210492105944907972057075339239546099225769699002048242966851233780189754729368373307087964896656473543642643778425004582182053444799145892532922583633933259659500971905078013439024851998494601813288439690441339776538995339895656699604013373162173328613889888922267520983531796603158749102488244990167781965395523287843314126473307726634394940265182329121312023994517048835091647151889297021251755872555696179911183359270603835707631034271791224530203768358734397832894219111127656712156198941094596558712052473834344986583813441538827348406494449033630015409863289925396581721489713341512353672564307757204817782918179236947559696755275017923833028099060957164407733977544903711167611463695664272751911396786122437773855850958421608483700440930286242478305852416674993003480992073151074404619927376)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1862041967924034450014214743561,2545432020815582336679549527562,124959521148087473276908159014647653959,64474698045630348486914080374340085321,15253847796394444981051801260713624,37766697880644963060979713261380035187568890471249062723741364,8337434305185374452907152270017402666040255468544969172722,562767652878900581089947543326973330233945554437465872,15253847796394444890909431647463314,162183665868252917297543796034018666387,124959521148063294317793955884223326184,1023668397244934492541159198223626385647611,766339125169064959155268676320050636083149405470648316,3828733724918285726870667277938457934355510009574569485063254448957439]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 10709703717556247225872458808517792847345012647104215856047260562770532163357763530999220184558466162447022660531640621101920355593374306844014392439255317816938128251897421957620444341679264044992953339234404147249936511998569626052866911315257290712155569960379536553295114086675520184462189474113119674980807973332888356097989575537275942972850050290454106076282238824979711775976440014210224720621724942448221713935298796421574450329492629965123960644304370483516921950794630859593006389272726734898995400081722664182238903661697953347721448471573857948886589871600139390923708553139962467846930880368838391313097162197479728674297627407541385052240905930374498433228511310994104857787970489169165470051308786617110833195098119143289726619360542263350282597220480682759067699220117700105565365531453624691449652881484636928843790938122063666673313059236718875489274110160553938167181387864904485505191276957770703367627633935774471338550840574323180979932471151087829987768441633864663576377519156566659048337377446236172679441155593809267733575637865473776277718607457093200709812004601987391393553191749415594152171866438832366981520666961348087386375344447880207417193196574836415394119686436499845686525611181466533006471941684221822958003203014236832703363275704944730930666184873607327592668022370112369846212467863443320323815935695825413084160819044246991584367583656914603609872096017727188781347368880049344985850023693123905933356948154262401953168121311862278729679334458319027419008664550278185211125887977074568347844257111901947004497972244975615110605407926609555974466835353656896795697232750858808753423634830770290608288817360921975985724004412459530363394677210245817290757741418315911736360172590770495440908037819340484468086158451436284982530613028463195035422354077375777767439369868904250257451644379366136497283638392284472410428801649692937202153387368911311057789799278587746773417403393244255801569241629763711789143821168513759866486645890854909860569332796653928085630199784555935131893088541262118893998219159335378931795739054990407186683129832225869323227139217342038876338498455877155418784103364862350278230708347400977810089954758316624134249720052605301467938684269056654032259353954497043208888598343700449620686274605731434916328018032663521164201365188033813017158204730222623628290257765570304468571056386886849043679243046955087290950372448451050146994817397556086806750789029644414195733173613708237658005317258830371094881198701030548924161532401486378637921308526847922539532346345556545323332506720507446021802907155936208673913066332507344083083253405825812218504673222285380477060139607726353794433209480892226415236483461535637838126874033214077673318770494496140794535587241368247147089832532079717134684870930470123469414544228026576605369638036024676859688)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [26936109645076343599570751629223954,1862041967333306261095195109480,12489440979574393893752543539455234469081540831,102313500504673434777739703099128671287349600741602,15253847796397396640247573709777252,93546988576503066954261479809824110266465848846847]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1642460820456051850271413836033115220616552691088481496997309296133952670614645732328541108220683614536920145593647711942173620381113774647290197209629383462788410240338186078646710392267010339144938862729574777747835877546616954437486335247294113912528482152282964819494653161771168579684825552675626305930252923190480184175472255535334719283664376509057832705897150533269722962823660687060402206290442830305848924635116041434138558405269236023012066151092753474056795212352564162187297831528862313869680792748539860879456047396383127445418966339081146676985090872003797480983833091332379279713836604375836266257330384372131278581200211261172207981794475231397138198503407110980193429218160383877960181290888531875577964001912267153616747949159080441661070223146235801989238055448076570960859085638040861589846936539135095750318780239783404088138290897524252695344434242605357137508399890379088689794583287528266245569727368091321068485943300823876545218626171777923143344206309030746388588839631404151002660724358112547783530105316248670733116372236342628979353993190266145502698748436876555696572204726247452178400022075302418007545427605318176542041534112231987989763509810534235498983529195236571154788279919275115362108640783006538573414094784613569246811084735420477629619587282670294615191241572053890587908068958789883892174390245423274528563013564219944055666200939991735510026899099346763612112340352452973416942921958388073222417865115258362802742221120475580317134806030614520654342366637918665152921389696904278503606341747515565319419975779929601541722962800421204738504131129895381964990276935072520432581554644230268894155344881559003094293137788980500393134505690321810208881682072928554576111889853070887421592742390873783506037974810912518676303354788881149594569487056799668402597805086080105495734077578853197910106978529171301648787777795893747470645239892308887000994635793411850729928796522182949020242871605845614166494294996657270334168888317523317454602137945351799595339537469525776495187810871421199795545483395327671518882383467242938682209632988812221438079586293932457787371498460497793568264245099483765177277407991095627875250796404207004026753120859758723034624467297754171165377262676761321566898660138881509285819376797121196518936030198565111332513431957112421689099588526699780725672574489817787985339842868511947497776640338737020992425656336185450749465791923187127544903807799266329199728468931282906016986774618970877307208068126118877794949746549499815212818228442677906689398017483846109358292255703318281536071571793359431410553971484780240700041131627614527045370043839231673957087486106347475325443806718714111653868140569957393815478765599912800409925649788918570637005304344044639978195417528148322522296546528256997644725635085819228316178621115781497780)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [15253847796394444890960009181948433,1862041967333666582061471165001,1862041967333396366083828935244,1862041967333306261097342757547,1862041967333306261095194749901,1862041967333306272101048970192,27585939102933605082829365534190575,3733854458529547400582708784115,1393921534429312035030989295164537383087103]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 54927271585057931425790232248525183303143240681852423788875636561680008770574483881201143413186949960343164356830238707123168490021062608187185983986374587493422177966684327316879618446056264913038411808066288637392851034751313166399318472644125734540782463355729692350697470633409943240875712000970351220964450120080196746725140427018091629251297484248438472715670957203791267056934271628923607508092987316295706596319200090048034276130490007867869768176220729734300806558823066134079858813929450615131702203073769783965156737827798322822534085153221925955307318452468550535545688327743792932777391182075984434838605981550419592808401801914351082526055248700336022793807884587522947533087105280533531056102686013954990048434813980492546518898870170002506264737553279800926679337515353135859255836996663434401588646920759261450820480919173523588614974375034680145934147310673653180209764525606285865606257163716868531236537524555937609598424998875444012537966689645422506800391652809734885139949229761814863558648272852269146256888116819760159268358777081427011157925885209550586079623726918676269214084282252125304617282403140248427666293775126434916820332845934629425831652903228840782552146783686453981841038504454302281571665948775911338746445890078847769804630587658923795003649936257151445377787215676357006418474674067386225843864627424232092458252405319368930021184200831865482721978033632478504420730081736057068920439509854245680757550544148859763949633574454815275787952042656927184073634007039546711189153984170514982928769875081514313082305104513108526527478500897283211646790721727401314784481293400310678899245384581603278249524144673477675526188092341895517427033130439157944896603837075851959287588893373266695607107633608478109836272185727310894754430781004226593839566052697321222199443447459857517732621188745203372299793428889173497873479641707084582569997983902669333109456339930261534478012211204828915124380951732079424277904948774436071704911606195116624346317177500318610935257184394911493805884405470884004448403651749217166677530044950973489284359866613268853418238477532389387047523799263708301369137819048289634718656730743246929334505201379328610088601664619576084282833278252916822570740784186656691601680295820731325490659352524735149057487904062215123198326021376130317502281377148451380056168299877930779036988102678774199097403430399959772591436955476647783738393102128292328121688802762443655170176494383363379377704095147124294778990262220535424888254405912643745905935896890115353553717917945729231701850610672304662471089125351170722807008533668415795942365040750505561052590819922792261828001939022145836196787958457000492089049054910102874167831743698031233612175511756992456529733076302986048307869862048251447877917835136966183834146592642966026872920495482015937456)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [227300044840491486950124595]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 52 s46 27648 (Replay.Compact.unpack 52 27648 116635628956736825036223294548909949755428318506063225413511292671870120688808976628552568332749284881159934755143691978020464485990164778674788260012752179540935498705449938819577899178608146208384163177234381311924062035996108954591706866186404481827736247248547802166040616)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 392318858462381171607357468091256233812039980626344935424 := by
  have h := step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))) 27699
  rw [show get s47 27699 = 392318858462381171607357468091256233812039980626344935424 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed033455.last (assign z) (Cert033455.linkRoots (h.model cut))
  have bit0 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 74 = true := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (392318858462381171607357468091256233812039980626344935424 : Nat).testBit i → i=45 ∨ i=85 ∨ i=100 ∨ i=124 ∨ i=149 ∨ i=188 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (392318858462381171607357468091256233812039980626344935424 : Nat) < 2^k := lt_of_lt_of_le (show (392318858462381171607357468091256233812039980626344935424 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (392318858462381171607357468091256233812039980626344935424 : Nat).testBit i.val → i.val=45 ∨ i.val=85 ∨ i.val=100 ∨ i.val=124 ∨ i.val=149 ∨ i.val=188 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
