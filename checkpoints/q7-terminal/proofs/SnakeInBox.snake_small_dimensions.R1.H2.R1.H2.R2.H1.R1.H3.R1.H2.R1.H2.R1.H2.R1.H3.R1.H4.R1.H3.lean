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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,43759341573,52349276166,43759800327,52349734920,52350259209,28589718409227,46181904453644,81366276542477,151735020720142,81367350284303,151736094461968,151738241945617,151742536912914,327691245096979,362876690927636,362878838411285,433247582588950,42685992984,37386885304346,72572331266075,178125447532572,72572331135005,107756703223838,178125447401503,178129742630945,318896225947682,354081671909411,389266043998244,354081671778341,389266043867174,459634788044839,389270339096616,459639083274281,459643378241578,50583172649003,59379802542124,332092513292333,340888606314542,393665164447791,464033908625456,340889143185457,393665701318706,393666775060531,72576089821236,72576089690165,138547324489782,208916068667447,68176969437240,138546787487801,208915531665466,208915531534395,208924121731132,354085430464573,354085430333502,420056665133119,490425409310784,349686310080577,420056128131138,490424872308803,420056128000068,490424872177733,490433462374470,94568470122567,217714846175304,367281180872777,376077273894986,376077810765899,393669996810316,499223113076813,393671070552142,499224186818639,156149175390288,217721826545745,217722363416658,437658516033619,446454609055828,446455145926741,464047331971158,499231704059991,464048405712984,28725973081,34094682202,64700649564,64700518493,63089905759,68458745952,68458614881,248518890000483,530028231430244,565213677391973,530028229595238,565213677260903,565213676474472,565213675425897,31947657322,33021399147,31409672300,31408623725,33021464686,31946543215,31945494640,33020285041,33019236466,22281818227,3664450022650534889795930886260,66311590005,67385331830,65773604984,65772556409,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,302267762492004626020765828,274910391472261,266113223659654,266113222611079,274909316681864,274909315633289,257308539654282,556419732115595,547622564827276,547622564302989,547622563254414,538822175264911,266113761120400,266113760596113,266113759547538,261711419117715,261707123101844,560817778692245,547623101763734,547623101239447,547623100190872,560817240772761,560817239724186,543220759761051,543220758712476,543216463745181,279309511921822,274910928015519,274910927491232,274910926442657,270504289996962,560818852565155,556420268658852,556420267085989,560818314645670,560818313597095,552017926656168,552017925607593,552013630640298,283708094386347,279301456892076,565217435947181,565217435816110,565217435029679,565217433981104,560818314776753,560818313728178,560817241034931,560817239986356,560810797535413,2436534410725430145571917435062,297428516916237805762154681,3723878398533872686337485443259,2466273990019768175309298045122,3169281252668908119269103407300,34831632655246777520326,20852545625784340100362611724095695,37931045989389130797265,36455018197933184127187,37045314008291889778901,37931045989392083587287,3169281252668872081673844396249,114634428634,3377255188124370147898277368028,114634297565,108812621969224267347792102,112483799271,82955899112,3060318349957280364976253833451,111413072108,113021456621,4169522296563682141103287046382,101210296559,3060334074553449714211733901552,309521760131528172886528241,251482546378121308857995506,4576185047929950455,2466248599036051936418873250041,2535534550739270582694312939771,110874038524,83493556477,2535534550886808491091391189247,2535534550886916610473971421440,2228519376366713533253748035850,113020539147,3050424504443971346348949246221,3458898668467163406,309521760131528172617109776,658865096222756303902982649870322852565265,38075268793209763008787,3495149591802810645,319162319768746440194658582,319167042423477280056840472,24795162540335207420185,29517529023204852633882,29517817253581004345627,29517817271173190390044,324003335781555780356018461,25385530408289024741662,593744332591394,42417525030,336089347386791491111817511,336094069753274360757031208,336094070185633119124132137,26861305980577678692650,31584104809011551473963,31584104822205691007276,340925640961069163683057965,340930363327552033328271662,340930363831959589640278319,27451601799733551108400,32173968282603196322097,32174472685761461817650,32174472690159508328755,43388579617984232886581,43388579648770558464311,4143681137921823033,4143711924516000059,4143711924247400765,3351056400671379775,4215747529126515009,4215778315720823107,4215778315452092741,35421207775309452284230,35420937548335619248455,35421207775309451497800,35421207775308377755977,120960507810122,129756600832331,116561923903820,116561923379533,129757137703246,120959970414927,120959969890640,129756063437137,129756062912850,402469848453459,411265941475668,398071264547157,398071264022870,411266478346583,402469311058264,402469310533977,411265404080474,411265403556187,384457006108538435426783580,384457006108538434353041757,37487243142355005411678,37487243142353931669855,37487225116960305910112,48110946171231213261154,48110946202017538838884,3855521139105272166,4143751515256983912,4143782301851160938,4143782301582561644,48701314047981123604846,4215817906461675888,4215848692787253618,406215605132538870822867315,406215605402765844655116660,406215605402765843581374837,35421514079465256784246,35421784306439089033591,35421784306438015291768,191337842971001,200133935993210,186939259064699,186939257491836,200134472864125,472847183614334,481643276636543,481643813507456,472846646219137,472846644646274,481642739241347,481642737668484,423142632912737698654916997,423142632912737697581175174,423142632894712303955415431,37487819673484644782472,37487819673484642947465,37487819673483569205642,37487801648089943445899,508035851194764,516831944216973,503637266764174,503637265715599,508035313275280,516831406297489,230925093015954,230925091967379,226525972763028,226525971714453,226518455521686,543221297156503,512434433659288,512434432610713,508035313406362,508035312357787,543220759237020,543220758188445,508027796165022,239722259911071,239722258862496,235322064867745,521231600554402,521231599505827,516831406559652,516831405511077,552017925083558,516824963060135,54014336708352823988649,4576185049811194283,393640733708717,115168154030,494823455625648,115169989041,3733767406867821438183016108467,101211345332,3377246724610507064585909703093,27585225972093525728077428048925110,302259497341767517108801975,111948763576,696978715322273208261364538733333513376185,87048562510824029707964866,4576185048468918724,261159709220025824889737669,309521760131556759919956424,110875218377,79794122149425116526809549,3179141250915274771734955692495,111409926608,59622146906760527679953,4197858474402779602,272035318491314928902377944,112486945241,309521759789261203912298976,102285087201,3377251560904081342258481074658,696981374102783336587683127520878750470627,112546732765794999267990890247228492087482429084146,17243083778656621850410115178735101555768401880464435108032590619511626913897756889599]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 389965732757838699116993500426674947485177374282066296070054018601214446934792063052388226161316192731737400513641633413680090016552366042310280350381385898568654016494585153594660719858637852868597273546336352230731093735816944330094679721122256300986569668813964980333959865260540888384946893599280706817923544440184645659644885533806474537565028112628100198970474831140536596622896334558488998870889880911457173630296851917307369154999191990812651957022773313453453748111693708246097967759592980446627395465842605399203074271231479843431100461747629525910267690282550899055425597746792806518840619897159605869721659815357204843457330200778012286112153874831210340306565930038454127331983690608300602659559322773559016987092392560231492134668395336484338576251599001329449395712270193997317839581066472065865179253026124301841760877545051597682694613341085719219535151600289487483428727562041544121817304316633712522451025228597806009188990089853583297288692137936262173268330626381765147980730207067336582972939521002359330634099166622519993420119964510641302662035600386539853853324799951101135668821809355297565796703145944133351149283390952909791733894569320565010293652960417648513136699429440358572090772719985842581117496899275560595860622711022901514587658200395923551698192565306154754705179209375045738426529241836245234551222818090144066125068376605078533464351930718800239258050590751324036266788223493848768553969582566793155779004212428054374392704248948028500814289758687400440458088864995402766201249972760302030065999649987127957167959273233066935310330041688777828679687701783104250983993518383387511707958012857649832806013551687221746033725550136054890038521964027751970625279291859975931941302425185346003320264127936693302640612294452415228848832784938258782041206412863346103988452303543983120500577820073179949886599869766465750017601997619342383933022606040853087345415926402409354590760647248613441330185210907812279803243965842301060139912183186132017878421953227892604434304799251961721777013162238160450840884526807824467866549505315642540941419633616247890478080162810881623049618355080964522324602790036386048061808052059586139019404864617889967543994566781751011038249541033131912051984624729359225220957611503718639380630700994043914207948324017192778908109689288349400498176166341781998005791295559407785575640290891075266097292189312867486032337138627645822484753002237075038336873145553022837790441700958136279041505018561096290811901015899761426722711820242453466435233767940056258242739573260698771881069448308971863424607846182687013670334146357233284127045902330299930235406413466966368096167448723813162667029508645318106995171082100956273157561428727176270631346494644912295546074340014769629884409612249886665737105570699908604524231216825246662206502058407312690498470678012929403481725752058406248033566759137794229059587322916378961784035671599651691730424636907845964130312909231677405340868001798412733290091611491547275274945024006923492562229886476235509858887113947190664263836313628912237132994264221778126812396748731458724920785062111164615706765728357320931132817577250489531729299705335157930191970079856257061578447680212699482191879433098810764509397075406930219529222995766907740464417815304352159284710686561792222787303895300771797259943646884405107561717759463588941245103894664445276808788559016542014455394042374335192150650579381098964802515070620922100440412839690446165698202786459981009347600635399440165686481827363553766784956591083536434724433486448709923593245818800632565537199324980853278361542099866701016931375737776815846128216860236534997103645050330581341725091630647476643827777034903839973217519583328237542021963574427714765037502114069659158836500988915102985155303980491935907931481517136747279347365539299287982425587753868459602292604281897051499791097318709854257227115081024108444760190135614110641265077873698608953298250590402058948951437812537758372267249272907645834839126812305625437094522595887130671887280232875253543939403145651015637568651611437879459678342549624621823984443891768680875964166728635166244050839318417526367887468862210493862276903445877404047157567675971537259215266759664711407880488991806363465361552863086103607579992790168053550402284742403737956098310928334850)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535598631629958419789272519194,128950532044904612465469050751841079836,494832045822494,259947093583189105867461152,1176142816282026814496315390481707389456931,111950074416,102286266929,3733781919438559667069225144882,696981374102832885625458049498727904449075,2535591376451691220324127314486,284125610047548079492370999,91545702968,3377206820907361338047317938745,57555030535047049515578,301050571432061097470530108,85639795262,37488270057640664666688,110875087425,92084539970,3377243094290768918002879107651,170161792854875140864925999330224968262,20609394428880052121035679034643020,37930991904412966883918,24989592563355908034772119896625745,2436492093598800619555543585363,3763492480381300654498920665684,297423793883118828311482965,26936109645076343599570751629202006,18256347681333354156123599628341849,4090301387899555467252321817179,2535602259293131170995455693404,2466273990020200852962547634781,111410909790,696981374102832885625458265680306111255136,13738484141901940998722606014520339501941690977,3044780834851951202,113023488611,3773388746107648353987053818469,93157429863,208698694055417311694596511597906006633,112545662221135112383379788224471530587968609620586,261159709220025824889836139,4053699314454565484,2515789173149879217919099015789,36159041524856930374255,111411499632,631633200001292682669240756984256817009267,91546620533,2535528505667450616566849016439,2535534550886862565076735365755,3060328026086924428792954491516,85080409565397538043753073525094224510,261159709057889641234731650,10385792168768809210337252948447876,4053730104536011397,272040188684022335027122829,3050424501787622185336264331919,2535573241236033247208534971026,116242682515,37487999839462923473557,297428516826132819005346454,3377240670830688905012785582743,631622565933907760608991022519300987163288,91545834137,2337513715282784948292176712348,27585225979347966233626715557073565,4219039902858040366098534765214,205376111140952778430257856206034571942,23041728543638316726492927288283815,2476107384224474260748643504810,494823455756972,85080409565397537748298897181458961070,20284638161718386992835151904281264,309518217924318261964444337,1181593977776751288067410575130000408056509,111411237566,28042438110221288936129,601694751844091182329732271051433319848699963189629644,2139393735511185351965554250452,9817646994826985257848702226797271,568766754356576471148506304424700028402001447603540700,20122269834927567764701583206126305,302264220284781517201019656,4053730089503625993,111412286260,4929056458476766007628310325896444557747328313849681679181,110874170229,22198550764386171856346478711604112552639838312751270719534294634963800954,3945498561837077371,330784182964741138007034789457692794175153831666774210154282488742,330784183577775274410015642983212810573118219874110863348932940716,85080409288097760022554100975417299885,1181593977776771115660959260818345474790323,309513052259448690256647092,3367337155239384912206964069304,225986366405764229705332955486259647420,2466244972258593059537140323262,22198550764386975398928394168304548734886666197267372634730663896194356196,309517775202462680950510565,4053699314451878886,18256367485953916500659467195421673,3377211657200935615718815568874,64474616915991933141948237692260455406,17525992734859062564842389647299574,189823935178531330647102456,3060299007143878265344639767545,5517648506535676395731737969944754672270317273960205915135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 140974485586624740700457318611471143879942611271462615355733800218885039494241749019469834905572486971933523187849984284866740319797338472210058421475693762456445462363465539748234008445953669927855310747715175181816034656420236511634953968647663411010091998638796048194451175002733156671344598493205517154595084620003205217244560995593928399810860992411517308116181828911373092808885817247657899590767039968592909377692093105143045779278310789134867402995357359485295051959674501518428083732300937859524750082733965168695119288909127614544942813534891985208039793585752328511646404574856839173146616248116721191905067134931889835485903893532864776115430828185343037693873537306545738623359182198880480327825076317380010809140152799276219241644420194446338617376241118173026222333692484512005410324780062609675403821452487229863318807069920600647680789955209635579081803493530226190627932546803459441898730032982654233370310670742604885504426150233207462561138747786411320140961479182465005649165395089761158263537186514737516172136148907437416495091238996839784394514294080513033513053586113161086745420137948004030389304039465421471128159737997997838675544698137273787815331432466685633243937399700101045790277645249464301495811799436529286584289873799185888058444596643924758799045781672577518776220927157931138600113160940233557801994638512917012203597123056839274065171863753055058860184571449572240888603706910590193087536703789200950203009611393442159603355638238570247790431096372144882155968001464608083602275731468201900078805315440982655332285977313903046546660090535240202854913612228801102176212808315849902596496244131126890930773505560472876341569465833928302590584548134128874238849536241551224852839338467714873143147499199406768245739071550031008712764912949023682751703355968462837225160965419465390291837496685128280828095878489734316785147295054792371651497904381003640700367244433184699689673144830824044574185585311675432999618209423907829562552863695069135822616641626051172834078150990575500784475275847679884308432031952803847284603292433286517539598542002041285755971861124852230671282280705207212596262775131858664664948364333952264376837304398521052340354495432469913168409558911882200574563892821441096188358949966756564684936174446050572669889270587113488511425895649745806915268185239676016209191900210878893901275597314450879431963956157411781759679333264144198599797309516034943764655475604223360878073465817428379510449497338864183949818776968640893197498965234473341241251630275976666473728139495018735451961366205409521322198024789537786080182843311183231040257778689373177193421872065036327140573198631560109626539301339426416360245277397836920408900981191579743485020276620469045321775318876486692941583667190906766291589950306955009562815550297106588012457806081000161088226422350815414102159032566045470831219386658346585114198323173495095923870394391943990991983724633201942724603092510316414437620346488230174268294632159133025453743512217825934357735868484525772200016052837721631813347869202785623722370847925687587567002675491357549888056949550168051996740055262246770668625392187246725824028738089)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15253847797601156380580100794651745,3050424500459384547833505518690,1181593980373573177269115593732552158483567,479409889449072,3367460469805146348886271071345,4017560535131853941,124239058379833143089262862246428638305483884205245,41525489723387704187843066222683368183463588259334511260909281117995308260,2810380322126337253,528174730519450320312138233037765252355304,372358007887384040822150378,18256308046692092958116259174454508,3733767407458171298334319973613,85080409585215458709241513236511724785,302259202175828143478117619,80427868003064573115442602205338277108,194660523972894921910555903,305886274800611405442389248,243021246106349826525369603,4929068430732625190756482102127165423044826337292018947482,301055294393100497089926578,1851279645574548188374347727761441095816634,2828597056545363387,309512757039468324679849404,30701677534551274885912347704403168950160622818941578346460754275914257870,80426164161795070421913045995306489295,40378928662385897133538947986548869554578160231577852066305535]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 248566689790392648432962082091485698386922919068857753850363211434871351359575485699588297755652944610232694292599231452761882611961798417069783580642880415656367761798745375413375392268644096196697733617925154019344974082829632562970949970145956204099256532157676127859003362640429316986188188268142915934007145488911086219995639511778406687579475929167365513373558665539958368164095072486848028294541425833363811579785412340144479354224503862772409769426550128925047639810914389815103886399918411319680363238119996245984034861695248899260103614365856946293420644411224689153450961186013302528162662504519577902359545898594023434023925590423393744245060699803884837914961690738673220672751770926713148183342418914212274135626952188275498683597258133080638741492118651192499546226945302372677962548627999843538807852774108449960539698864206313249128954370049943407042183865569157552174128679303270878340721595506032848921858353067286439288585001960475519360582372225441801418977000879047623082330595983493320152271288982500315264271059906830000643464481442082001727036237122463277082405915160868342799902222490941458447125209832057233457423437278718619088360524667005977186015822797790122673648206147911759427217292517883130852820932196986263339837606634578370948046923707179309711580409613455009057095209578695765520318056080964419533306778610378763186187882395714928333586681633795137783944744035549047925317654679398293775003425636052278668504093662372627674265158777554745930190339663362813187136160740551466880026615242355466504723933114875212491177013021035162374432128003813800898906651155456641350247831988917223859771712268474633500141782361705380362325103275305790366304973082706639001423335417789944020993807062453881760962367000473469224347258993122254654662400751206005354775234334434660728655176435031248516255200856655209443318128082282342885560890976169147935866758776988545139416611394018544854830890367360162410511076822105156624034373274898752873917614222890984135846227502073391574841948487951953734716771243326732889569054834246417563662435077010574510608997831583864769226288793042690118458420751344491129075487930200947665915510007010537499963452785391026670540659411126317090544620160016953328035776399167567303280097810714934193884496759880146462251644246589224804738333987009347769798072076875062350227418747520585501411148475737061741359454237489177893103459629475628041795447694818832350383172402960324464875268543979232541856054001429069056050179036075388826172217398948229844384135612370192422414792311292171914027488165393961476472554853942112280247014327748831403908638827522859498915791074657099693363807429376105828525860366259878579812822370596540821337853522991017143090989776735043505618649275476368120240032939451815786031725802383073437166408861074220098331561957373)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [116242748928,528174730925098512385171641516710278075905,27748564899480122982871284213552838,10142403232972954777644638879225546,2265004514635331771659915915425040486930126,1125551385754123657094606488380885407597321533097547476,48111000214426741708501,601692923673416160981015881625458165013236372639750041,64474616915991932552030775886037522332,3060342538067312797528396535711,1267796893092868020350610970529,22879518789250362535471986112010146,601692924833087580405674688755181808508975211119548324,702421235050549459210682821827943744542633,101211412394,64474616915991932552066811280126252971,1645355851319533193002233959482850736184254208929625704721023086425917745482995677,119123445254597996084058419401997257832816718780392,140260270490313250446875762690755864220826822489844948875546084385945744766279416308471807]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 231496638027249314250951935791685317633565488298511700601827769556410858130546114200694991403942581848312450046093004552889321573123398552935113836497316499355314364438828417034113337381690924525565662960365195378292382933883742735736581332298664051078384495732257214817575629294627411900340442755185025259832457278970922998074430053223467614541006180806734610074862368543407857100710460011090748358060912127722336593158973715522668477477328051739734749815112712230042263919545057975164366750783391135361440299662757849760636402098706058150828343228500864427715493539858833055412991617869740040142679956776489563822714650605034581446304619831275253414283996586743200079277119892557353240753258015564615172237073388919459544097999166699701574930585285204313285387513517033695674822148704473775520910336539804782796349264172491610813406655548650480555878026820079506697373953896363020355432337184578973312281416480774058843856550697991668582195098810016911274118574695201496982592767005057356266636288450070227232466330729755431767726811689802803690821876973266093294732805738677835807311000218449906690760848537063813149391449655052306071062479816700860690680373633909697197014487500862670582116184000198331330960090268115831229080842817099418614193424697359093831352145482869660917876808249888028171082768930440029223054319091433838133477886394506142893880481814902440936224698619629849633936836675695013237555493338370169120446630619877581977282137105071566013432610563361621033441187463652412387983254860704616225874769491244646067944022940294405490747274497542862690096260852142512443298251237883405981111389079070649089013228864786078531494418951232508400579287664702327639909272592845591136972905147424298444385369981981393740340811126883803508725529212441058929042700942982751109044662278364183748881132994539671187626349428649924429988316903371266832359741339014052978558903115678062545564215225172826514480693648462012251673933608321848513886719209562443937231376325354615859227854898015581528086280246088978099208230878515275557796281472573373648516630682089815476661549421586334364501437186220824988108453818491736444248066124164062647583833691268525099568130267059017998309087939549201825886499470220408124720047073672051417834306890783473227388756520486154552522402283882788045395791120191956791670939770750620499646637759088995626181275302300224344993049867492559463797630578175319736605073833810616861266396200005606482567319595472188831719753774293057354801693590368504890560306580313854652073651807718582370820239059335643524616979733949805689926714770931211153318257528271582566630172027369020969558255288782402950570921565986484075830071002895538441413714994860786053328669990669222053010910484283614750171592918042384614541467488807642772371835120939900978014739055936416384350)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1731562723456584697078994972912877554047019,73448843221852558632135562109973589353942485211305,143573987109859426045422714321969092779,2060180081139792081243101993146,3033349470823141130780731363315763081855172476026427206771718050420942,673538884848700390495872426960267365342807285079611616,57370764104584937269866429005568707220218338482442,123321060204446070283442456,680629208458792918860629032864177065433394,3387244541138215607317457213747,82219102154382371886703177114598433774484549409076,203562980413257303427266786226657290531985063505504754662537016480644138146136,93546141338791507776546418660038776874257357904219,203564637007636643152203793503800175959918731042405589223086652215288331376997,2466273987216133617575040686438,2466248598445702049876606228839,601692923405785423907839787919693641173263408169130443,4929068438405508781283251787889995749681669384812546398709,1600903453714309113313969302554450941791929960928310096968653427822851235955350014,3260942620772145663]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 510580852980627759123611408322107691738184561810200487123582209180726002469320510918127162090144259990616239679236002470225776916696993822529947627444330929319887630808716951857104655985763174363838215691985026450137094435489997857061588710380893454912311008649904174689727513615844584315933221488888029021218543109179880636195637811750523039180062467719612200632311380806184668117788823252718480226357966118843270561128884751951488585392289782950669524866229051889061558850865293904495834038905910633995343004460044291214758187380360990236369185667534125708805990276764124750382989829003278798889142257161879744724384155776079825848344082897181524144560291202260751907688898882511563499606945976516890735559375332968652417729947875161970201597622762224431071665279894651756089814436711920213564692425329882543024428266582102521046659978185801503708832719993638852821740067808493058857809099744806131396969835475730709919284877887742053070879601215884129771897784622386576886129999695474177007072506190025547794868376996735722247481158446338448898709709495252424572389973582123938407577602722775742365848536192884554691457831804742297482470454227134369032748781701883683958845319971938416551102694494891506163773566582981371246796839750091471882441018394023813002429180410439967091238963107996972031989753393433732177220374152264069277964196659378447686699452356595932857223012702789958193741104410378300355461022748446482802333510921788743517598680725947564952463029696963861512861853428377061629282602185140989400145857998260110006573103120728653710782585722480581846339771697493005399390812941519409273807232589540737708784793740236210436615890899833005756871845210285043675922923550921795482490696373608026608204447195450099881594565978478756105508584681020484083710835630924132085110003542249080133105063136366057699757831529541282713282298329273642234160484086506557297800887901342169327501119497700686298215671548469655241193932037141229877177670266751068123142004515494023036504136093708247781577995937435526924649062423570403417885932132977004627692404418453326507463104620880586869161499045413613421948415079852554397265331552633629409931651535280626589416637341393093619734518571955987525541936736099384378461463662395997517934407887340744425770056993470513151438627606789026948404909445645636078734290982981602455916910162835448404060578552968040776686594710883629657136707885861126324242597972807316015056918322639557914880270637744249329526005740210125996930585995083219925348251997212825455313631608969263098281956177685003763640006977553247830376782421438729733594636016537616723821076917760728657061800028212433507127246869017612430017992076905178645746099392494244516841106568017141263262229769582533076854843963095370605720609557143848081717738648796813590281431394291484)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [77586733586,116061749163933394472016404,195422122309592284486316439263482253941175369260671689152291877789990067378732,2519925364225577085525517646999924903978926946458749863725680065263623443791223367,116066324010511268015774281,73448843189182791004374974111290727682276956740266,2069142770024421090913625308029947656936111,252580904514252299758393895815964400307,102284040884,37929965000122960911029,301054261105141609619659451,696978715159736629234064565714914112051903,2139420335421424096917827361507,27585275527174011304745961651837669,3070322219674024808780246227686,2179039251644037018878027897676,11107110603837383562805582005954726714820696913,85080409377227022490488878101558860626,73448843189182791004374986200548923828568703802276,27586305620232762796309869310385062,370281716786195441499257329422106788721606391143387978427284462514,2828597056545364915,18256308063624138000530141489306550,61149761787264295569414107316995103672,124237675684624855792586653348144143880239293537214,3050435382119944667201675074495,3377251552491285059775043869634,5517627548965609976243476472827207471154974925202045672392,3367308141019678094922330282953,124237675684624855792586653346815545961367978253261,18256308063623104982791642862754767,625360032166569850343780287024673965822379038419781199628184722387,2139420333945648542224044268501,149555675657208943223898547999852141528,85080734083956032764054125557593021403,1546306885697102685923231683514585120644062,4128781352435745132003603487133246570256458026694420989325201527773904349249335055024739699504925238821690367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 31738667224802416026386897184294449332025290719003444259741424893949256547337636360112451959476303701247382919371903971644578266947200454881470500109815144495121846636974553357594672716068823927953413511102173975708060121607141460028846040893464880592769435395043396098591755941360504537147452574989510181701609181422741387846103774905239719901351497829037156786081079121695314804237694719903488482218231618793809962046136141336018333871622080691282049889192906910643500195181787364919038002544652598144431027907921251241842008450519742823059280211331426530901640641282369549346594349975393177808054229460951601139869075818353173982175460554604992019571396415742534254365124911224280615289667433392195742867538984889402724445634959067212172176134227971725522909023140119429510068053506598790695764240632731415440836592037870132933480809910593467886028904129003088464006472446668473859501837172978863708506297942602043737904953381256721358453378978552212187516202800050611824952205957330498185472572976653099556414925303609916461434307124724515724933065429991133360569404183331034551966507654788964124245310216967880643417768493700904230693891831939114945718186129175904820403964663972783785073024663782437180970291454492350544080868032259489836031972293643684527939914740511212186753410953132376383984595953270766121653677219091166777390378628954829180721915847744843627214828773202419466980887337858004461691688360006198491657427834273769160885251053816697416582432771369032745527458825723047006851792138798721664725217682941804788268388112753119790547913658850300555710376987013488039202388620698590706751679905608397924886933583931971727699564460017162060523955705684308461028243223925417979980979009351997950379177936671709471546817163706011302109022168808208554694398136411435922345629682809321410043948644383455035980903613910537585125426559670795998954803418721623972096900973486956954665615376377550701807969967292440832882157104083641254042429431932702878060031405755588856949112936702283603115485059647629568575760485320214537643683514994090442560814076660955584475286787453133929806536645378580200901407020164727124423802177658513515726995556764245602968903952929176975546977046964943263836916197879430168851736930720744896032780967170980530375394036670757342849425776090169579895499520700510691372254247096804272612464313819651065233967192930792801902942199367221059543815931457070224152879698296427035570883078633523010017359300602478212329608604122615672592110927797874473791718006344196913457801053736673761754659771678067488572430581724184183438828149071220979145883381182730424482559663374089296367065449851366828137152347186062538213381890689984189390058559513644723196812440893935855958110354178603153252700295365882994731353910185927633649152170426764728077551325971076689967662915536402154668839329364735067293273991679800826961972941131320474354064703312)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8965923240867039917526241661274321971480534342,301046291355035431272226127,601692923405785436535505747876396204863007952663256470,301058836167894457858006425,6106198629955897389970088882632906996972172516756682317222,278079800231713841270136231,20203270792871447859847963581652401,6106102843504140690366214148741182145645757965261611376127]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4978838464881124260350580528274537369483917006704400774322583803377137397114067806669883856426994793198031909354702971495444266206402629707904205397440492473945990582975613592703369996963548256787102692914053310768402553633086008846124431065472002364201541606131021182743737755322108410734525104734702575956290038187840764661409869853546411365734873017163430308773920828012489180254065970732024264989452530292343217069378742694090650008337524242413280228299002944275477629922006130473313792386563735718388232137977983108751684002167859864241366941332290792426379826160557795786996178006752854818337525587082979803070398205299314507814090981224867267131407475267916027755052093521670762515391242174334563933093686425641846467696252571354947763135923879549378404029632725102761848261880902946891674416308851138315029848695422695670818157724226781503990002415404247876458414104647638665720679223172988887511311438339677444573936454591646353364046279289162754871484792265954047118455429348627100739871203966901823196528733632585255529041217312143172225451636764395109561125355765145513852362898047030965549447894738467958427036881092946420733286641398771835982470522045874819042282447510287548995534560948930214295587212727192565109142342663163165899194544657928943356260525140475499396376886897162134249702097790939338757879849334948359914759747652046970532157746999648737773263948495607709992430544752166852891287475489688980817230299855448213061854059919175834686400296390276276588558372066961353902732819346193163883504152914351266383404765393065196283520032841957067899577836718774250149819732997934160993362905807197447842955850968051315974653089257835464176697094546883411557632798951613785229193151450988285849229107641711453611549923376088495283471416982476143652104916728181629260864666156059693479568901677490938841135508263924422638324780238596805128132768576944486562770622760440586754026469655679746294009848031305010834191514005874377777324236814498637454554638393581683558929600146670302362522115311552473368878421707731324824178368886777667685159833031035515754165087764589292838885093978615296635923717884468131865539289197331367385633031154298802916951353265408272640143385120397284603003286963155177081402028517916800976934818013759635944380994245304086761990713169108128519661862939753833727015310806178126373001546726561429040991024752511829139274237267491544414140653910830516773027806004347195733727012866192213876200904046519689735822789450836906813367051699027728286550745419344524851766530250551619922111410527234282569650733154502240869897829604125656094152645569156779206118419149742161897114314966195027924711170007878779854337944325692886513169813979625511128240190719377949340653831345486561326189481872718242853690849)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [78433863720403438731598630887294115335,3724005336778040008708385938952,3050424501049752415786249100809,424454711451203,2466273988249313421886431698500,2466248598297911836510059732561,1094473051863652333682402546518076711673684,354084893531990,4110115687248704104596461592444,646599755026307370345416189040943563682798017655775179,5575817922198751982131930043616750952757469132,680622562156435875208280186329252418428878,2466237713242808569217795891155,4732909005155857736981530164159711391139743584716231155683,287376532375406765173576178054016038670180773959966693,577734891191298949938657565499848944871125845006491625,3477198974897430506,3963421551891933935776060882034057106535581729725167936047534482006015]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15134674406743530302480380908420810501930467588303068879782585926071413695917692745047829342993334221250965774470505650769777933557689278267372881676777146902795120205091492924461810433294177354609249660991495367628691465601587574420977708929996795407056238143169610448322889021372616919551300140114857803264624550739720187479882005049777871402507006349672084046559592129852458801888342843923398754506509567204874117267432291797348755410653321806518697925195405510911331942845370268265650614452584039637447885664864045638802482365522145381670442183883670589317737473947137063095353702918515934119869001820002503070976694169002527078155068627312228022275657866318614860625285984917635011857187475478247809078510600859086190774167869293386159107967204143370532054603023208043865677308595385996328798338772739988679302905929696931683549677474655074373215722157121348918853863791163502866539980635501512243818890043626866874432013521923032222666212170031392315579135726313748009349136559255294322957327571114547764093475185448491489434238731141209807189046705173443074426566315785059209655716838892555974337810191785625906793603310024440517410282582413486448068940699511402967189614754893096573685778133662525422155236510638081477756820719803343575959217724514660145125076456848777413563121689757407713520532098994989916502944242913615552993092002755743998153462453052152232849271503237752315950939457241899352569899164764328411414401065454466654735920129451814223721943224168012405868075800384456972403175612603672186924467052734763978720920589280734779971157890333531452341752159233238829818530685441874840562376381235445955015913895523132478779688431482863422052326787492661200318376833150277747925096744867360150116631112757311558106442661591927778613943603451861300181106496111727018945962068175189976538715393541829197647425036389819353578888456172431697885803065719242564115764852176887941540327157013465696209186441445676076264782703705378019272025806220099820602099339492120866804096543418880426371978468238400713406204809589775486306349106299374207642416594234346892482473307207990266344051182119670098093699771517263159587473917907523861971011875155464796435303263366044377276776225520741175208279948314842844824979592275799722971057867057732189045354969432270371646530330544846768811950939040329109319494803861785457961368567633068956349860096994068212349150752581404310060510973486434951501800728221363897841565006905628094646751825828188123706596558905852159225270106864744851373684168140401785856347065161732984819037001026600632139558371159346792283774647517829224108260939667864190150510246233680896177426212593332021880030488976172021574930647237037827687399181962930318914758153539717618499683640465154950960195786761946074298244741068714031218881616184702313814934897737031658227005017)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [64474616915991933880052187821265789010,2297893584083225809997921525849,110338154612,25152099518877025883517150947385464,3763492480381300654490599137411,1137469560076485210703416308821393728765678199729168522,70525840083318986578441534602953101492107021525292,9545742616028836119206170336363179370636026231,122967302034352671436524278845081788803,2466273990020038653000773935493,27585315118283906760632952316109191,10385792149421420763507960182350217,646600120624892948404996701135900451993021038283334043,2535534550886862565075661627807,115706864032,301054260744827251150954918,80426164161795070421714830434681364907,112911037995310354281899127650881467891397134262711,82219057427646795582206374365154595955272741167551,301058836402152021991662017,2228558066716586913299881271746,2466248598297551583750013460937,18256308063617054180519488487596494,24849198876507328916309233743588353890858496355784195792744211901436961267,2601937661575144366594443423882696973665358902098317754889876309058047]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 316668343271070366678333353705312686540526696168009260566603707810713557313627999978030346968542882249900371397732401980172818851989103095860818006961008822248184704879986392299140866584043573506095396324095759598618877355437517395038679408859755847541099577418795160354144780374323075145761837390394818473981916410863298199258598959027231061744014243705460051505953633099455222531622789759739146693076820898858071569546863662559332461162892644432345471990182072329026929651572284208242166958572502631954413378456693246081037210028799716794608375140703270508508748963647093196780957786933490666361578221542991131785204937250998893419486163398899961077286390480154073899754345199946874905694629790088219113867669465243647358360393341006566100863751279251174084823134266503261781655181390883268273449242091050641812971099701235192617013022209942968282083288074601059943522867681749933991103220456745965925451813070884254827693689865089909023293204357467023705043202816664670666222512275348394154337348789563727240780367983105802838181930437089477186223768556226044633300483464976928698296692894183361201318027997666573361645179363661309116122183259333958685465210058834929078871574131057811670740274440048716808183823005163527434725058346056857919093764704092181150148480507600659780410615047141597503819548833717993074800572711710845519783819161401326646808087383776541633696269516339872715805715061411692509048786269414075914387949809774631817249498699518168833667255025560829086376472771086480652982151293696431383052062875363378345863822577223206334198643813233434241269463599190727411441847687445108910999395533137573427735627037783742509554183489510928170543686115099783728823595796682316418485170971128291578394095815048153459969989370093227306414680048569255504537497338688133511985713230660997032665698070146896460519757532356708796306039380438281181991140160737269747644960788604749663029181985681129572472242414498118495635790493504894763844543860824677855967477069928961915425352305263027469094643726833923974132174558334165046454500038682015878004423455870766198018934377417932055910983860557200072778821587274027768922548149327500793334725484541553891523554915604263742306414797392863355948866130481034528896320205572189812140378991179747192067742419999427663079529180743392695362790087430691822448655804265868782636819021742887040494146010279014896568477005990013146114442550621290282060432134548325369614070524736693872362295828795495752666055866756276798794878802625428807515389176370953276997744793586618886262712172717804585185739563386865096376991287819830428597819172102011044546087608991189516951089705621182698730665973252721228076252949980292933166222563565074801078362173244180848519291459042692204895786753763810998653248723416269732426945520027654278786969744770935367681682442652)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1023671057729414628882915669680646076408447,302259497341747719458071168,2792943862508487259193260712577,106578027138,74902381187,1862103543383396468003066148295125013897864,30830530399284500837729461193286281,170156843342767537200156041781783732879,15701123943942957773698924123586785998763729558,233350873107337140795515592,696981374102832885625458265680313627583245,1165251784183207534082784464863884499657637,353826068586723792240248446981179528502811878508186809437482525636,3050432971794649077610860651461,16950243347468194056277169904536268709170914246,194517938310716918324987055553290570294529618274492221604582674471884861875187,13660991552818288815591660295159823948337416298739463161908281443028825120244412851199]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 266421723383222585488489322688214015365649613088708353063355669875641463342746641833916416514079380093758339785800646031629709153858182005456944543849391557441921726348351963437000929470370589878860446890067998172268933030580977461554530324995444055557332887425926764597396904029523858111386242195839119790788164430914571176656413663906501863867693147020090923126773281313327026260973715379694986414586005341214908339664341253704079657364854338406221461047682793119729516172761545843307966407334646017632028681183996407217210099545655602180267237515447255671014545698068325050047151210759762457033201820228896781377861015432633555926114061334806959833351637588588410653109333795505092861488955967707836685446037233577643852320135897818482898630883943213140402506035155644366685940939265739980750890407670828148491864947667036502310446303293548605907698633022946235160514493453154965997972258410315545118547931929175853500331874277573361511109221642155492223679967409014125682035244977693385531391147090840080980074481575075012475714265193385950630848190391664703245629089364987748699071218444845562066975238197274672585014686658260487625532099211857546326748378976865941344705890933204236670902141473115696854361020634237835798555654349594628182544866185510450180250746283431916694572403335246309119225015769671827970518668609869805566240695968261653247562271211958650365326735689840738036328665052762184861666389527227561946919966374278224727184369268431312984635054723711900601085067366335561992543763912275433958791559463855733834949445151448040983181253999074473434211680324732270571060833753449660193254732978487748721993847096806147136131399210230321703175530422404453602643515771705990908436942014963653736113716961712791597680060734104028332360284765034310705769667603853400839676846463767457531551577465046671466826058591357450155798296562509213429062927060046720814785406386020992573107651423950005796138080228855728831484077514384814301751221433826610743070259500366574436603300421366757024760198545390342394866324972334402016708726643882946493560769360017824971842072919823145449940429425365251875301053819747391869302337095826847215530435280042217333105200995996846503233334472872417828166589779818415525648591550588845755555636556208637980454203902354151707294012497883241927442205454876805875478624049191669057525520783574982239997327265776058407253908400362894775307855427068632232077759279176560556460900473906081014487724876029342857305906189848334829607926222037443188156527038299401201162309878452878260168504814428220194816914725716214632615756080607524385828681002473108594598038718683716864005907234563889663102647418841074907382950751579391522159850639066944722604830846817353896225962603145912509885285680550162861744021418741564444903319152379797085512133194776705892016330933869)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [124959845914235184189809017510143632497,1007348135993698094045432646920299457684605,67601989059053925473968234274017361695371667448984,264782796933714012692948123,2416735828444972180940004828389,2466248596231570321483916158185,109798991082,899408565118187,807049588385004,2466248596231732453269524751600,1023668397326064133376716770322430296237506,4576185047931004356,409051884004808,1862084286377820595674504013263,24989741192332542303904582723053011,2169104299258444046903465125332,379621155220089734597256663,2169104299258371978308670531032,2466273988248881025742250452442,1389382383431728393234554079437418701609819793123333439849431298961325706308945478599357900287]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 157619128474389042248071985896886384722411040819818154257381999590192730154861301873760808708579619727913157100805527890050348067009314603103303830933971372556943733010330140065967824592365075754448324233909833469876863836129822655570692094180876218281919841860483776412982505725089233814819707491566630207055042022603073872804743902267465855400850681036825332299607304055878260701250908697549445975526110202501532898669492293520801013737656983180437590837140939834548426742145345629281088583481106061044766005314549747298810367203451478829279161735217854305078944418686877285358257319526040103639733483017388643542742690253195112441738928399085688819926247512173963926901987222468247844809333527787465000220709543084449185629348574477164822545483580765228332912367045568293644919611063741561848839591766275137713766080846063389798143098146155218677958322395845602342240099770551144297850679717215080699781883989348705084670845983971120328774927911470228636651470670458796748298528908015310960317666123880993347905837727157728494425086769354385571217576393950025171014117223925854187671111950895660334862622025517682030524788378164417307221043170948438846657432523341729392239225924748625447866854879210954303428849827229248278435872483093289656258426580340132465323216099147769575979771236951018146299361430065292723305079508191813461909005724776871064565612765418756718605354971677424611768468733762942674925196735758279359507613206528671868412359425022291958396099474542182731567905359161364431809404953824720590580772610822374268849246196966420628287767278924910372856782986948935114817071545538210104083974703465934401715601210772917580405165807971485797704546455137095804425973289685549846876626966260301221394143593025209072271063288605662252678487528413139810870336325767521836158157007463977826038894345558515558758273462328707232116944490083471149528815476848284005883264033196191754092782515586058507303686399353387985852654746173063266429283548915125199236118027249703434956002808112721321365671593620284032879494522745078240048989729054658308769555498255722701343564413849717765098418442856888445276086169264748710638214563679141014420308145458093308055643208255202562071208251646586509820422789379934722813874865505093422777415765321057748643072729902064973888051784259055782927711735325095691476552289616987105982335197285658055200381410768530703526359022965755577128822643896042419626482495041250067840503460756778075797048151367648675755104894279609359434279271078598718022777049052272794476594842105882544532769486328925387273223077802318975621397033050962633580447344122262132553624045872037479935303495943224284798981063565692311029725359464884812459985804248985229638584718273229249183435762661713619740160903824485311585590677204345513246905589660176428255195289536327664132554051552416)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [106578552487,4110067324164306460788136748714,102283257515,152341183463883870201980588,257529832185680823421380269,3387146615047827863366995224239,15255103661925854578414432041372850054903834294,424454711584440,4269790724654966457,4060585995976298829747197257402,142242649396783601771417861908968154811,2337496788550188712019966338748,205376111180566860277685835362585945805,1856665674654724218732678990119556489029366,696981372074265069188283367048255860516601,61151628056168058066802814175645673211,3495195780149553030,23041778062448813420871201564534663,648719913985928,124962036414472378570214803813282523027,18256367490792277119308428443756438,2228560484715800073155795494807,1170694310483776818137448007772834435311541,301054261105148214207883193,113277795925603535252942007886813411369486239606722,2347414817892966678427534108612,23041728504950476403140589309536197,2416686261896054156384208562120,2416686261896054156384208562123,124959521157966814632076998075094312945,890612472096755,82219057514731830068779735763324953610802342537215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 167064073157990159800428756858943617947812828820829890716590112357527629423706910468746003715786792027440710239977791923521716089002838913496816938543080906893659505470472335276920944909337712293100148816312102711643963829304118457816322863109256969022149172957954189775788648421400021813037319250570367778116788048120428344873403556799628583508882866243471167910856398274260578470307498284730386251697673269359511069668283084798840864223776788106740205652727449413634435871409758658206395203094987299495310617142394531992652387995003684562435732809069303179737178293205941014786830440112810414194765767083555469302943261192751057619092072650656826593610097478788499156086439574667781259664108848621631575576707073530555969048717581648199152577110887584480768820657535774614373898944114620085874800735468947536205506265911410411993863167046252986705945952958312166731742562503434915244897378244347102267436792323658452967690246899497051831398974661986243093277781753189308998194577715885495369840507839794141148837874796259815032190571715664208869128761244163081886194991891009950646736350865201115621838514026634802156856388957435199039171217327879812078666536892240134882138851881167943070568577946756974539008734876160692071305218219314944251586845695037436964179251940957574187221664840710283654881343260755102144220464021153614474150300831503634628490878939438661587271958657610524685316216207655026993283771088189783325412958956709506676995995491944448361981328522889757916549553334966841592718713829452309713443438612372695397760519101044301863535207271407318324822639894620474613204556983409572249808840104093849675458853860231043970860309877558438749548369355916271506877225085499699348796318511939076739157731276285052461116541792421508829943268520883227925727385031339830622039342188799247972032908048549628017412626130875551020901010243369610990616908028206197211678906144254842299410090372191957028127091902920867585099501963017320572149235131885003247266334199014537794936967573288967796782394840570471266982836425029286524301631854987091968283434903198284516130107548715360221871010837072636751974918418072326947339657977823420947609040695040431236469518213105171037723012268454257384146925304105839180215257242735453610677012905900745272639797383701615846863836597305423584559989713558517174423221142346111922536595171436014302366863031636063521829691850745702930634702944140156350374613168780808220521990998973541266296454054804577645461264133748620651681606452091922349292575606422115151799461762330138302478060857262422244844031123764491049262229697104359139884016951950495331729168860868107583015727297484120406569974884216317337676212867008235216799018923542135570075429629157924799034075458038235372538049437155384511290815222712513671732684672883557992766926573792264032565414914628829243527216011320844314351100214236959551836812663414647836385)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2228552019430148689280335783942,3723878398533872666537685198856,33798524838147258460169,27451655842929079560202,15253847797603370710506458971285601,3333066186584500322,37488053876061383338097,20771653705709265106135889635747960,3367348039704012264768180725904,73448843363407362867895467404538472644150779095308,1851306234759358400593474236483269607172371,3050424500311774540058531080468,61873392479239915614567406556268962052820557338163985624213788,4929068438405330266431306128105517532152188796309105453378,696981372074255165667969084006056667523395,170156437654943246659408550910632569157,20203508500324447785598174813792589,37783417958417406110031,309521759861312199807740240,2466253434148836410800905922906,5709671415985549592406039775544055961714567518,10036538714044224496466140976803830951192439143,83086567383553278263019534760922458474,631625224633317973171051494762553293810028,85080733895783101277558023752713382254,4090301396164705704361229625712,6106025015617209934519457405119060931531490885633057139093,301058984030176400136874390,4159609104842698049086676150694,745369131803532012306673383280738496912226263203228121,124604121355442716404077644044694189434958868916716,6106063927732928460476928848676810794387818469923030739455]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1520236563226731961563995337030615986300572411233133913517265019372945665593504976756454158965542454599513142245062568739434046878046376859208405665410231929454559164706132270428133757360457561845334417652176416803533500346747851674128013243288792891715579565864488054697313835292127259195266444885088236317245444367661340899450408153723089093786662541013065274842017160932185082832483652495786306658171853311089272297068675965128001157911220371217649383761069809437110605341363382287105004584627571007656887225268733345561986304490443574795552238962508482868621910652852249065594867783062565580900504080384108582513826701202376528507182659607304872005682415929402723164724101047297662361434611675722348655796410244478824922379719367129133614446561837025997147565818756380325930754167571218477523780143256401030101811956908006726316605999788650482679615265711857406431496529338134473265187100437118277771872981648137631101842912600219218412932735012911649072946323981498809680164713954180726273515413385408324621394926498190931387842986159487897703130105465291668176953271288087162894231821128668781795371729159266989780413542067238576608637610032322926033616150135019184119390925327091629011543392563966274174605187957559925698373875361477832294895254911349680653559782301347372610795721994989832443575264799308133317912655393939623962285884766501984456270509806603789738079121759232718545613248705353238647930808653288228028663986586474065361434644908742766872471009518913029636345266299188665594939128343409683124920600404535850094633497477924242550385857684279040963019727942977476512110412306673968559914436843071386609749506458032246209982406045606304490219059709300738379222198964527347766410526123214474758421260135703199668999180983764005724201651521401126337971989348770162343533026693399455011063266881486765877662579500621134908658734331946284535295694528179041510547174162473122313237692242533091006263149154378135195132971592898893846792984387304638730174655826544704926404976065034250921386802646335710813471167666167859942710270603708037112072524774119682894162812809782182650174052667755325926950051152267346021861937321424738197733747266403966546960303155659247946047376023509538349933658114154054757612010787373487085155230808617271041124554836968498273865190183459198551512922595424554236610595242119353478808846371679302083268767523799788207463956962591113455456492885375477054408986386136801806057582305868238544148943533935010177376232950104200174129015424769324393796273507266849880167250395935172371647602603581467691845051475817037755630054128975459302829509895455633310282978644852500631533109753448027433108632617542935152983369733655160585395087728485433279197816509811635981370734646749426890050461019672373355623455807445302830165466487081582308329654221727256479743501845753515583118942)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3050435382119944667201675078183,2535528505667036074293287660085,8386082066361082409464788829208366137697643082,577747679464587979483566169998869536564472917745347158,1165260427005024518694844263140356824148988,340889143094269,4149729772638447439435330890750,3050504298417934283138130390015]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6305779833826504062848009891567303144646552062432989511091868303109097570691078734970059356992272307833348567649451026072196072347477604895692083015829308472334076184290565186615465077308453591791057687909733963183663516988111272366539762469654286258657081437137285590981457900188718462778072738769290877025840079127780493759579168616184767718514660730974807601217070769336260935349224647614607829197420197583234474302722146922961538885378930205924598447414788689487703165380350936117215979005043200768559775616044092538993638581301622175535848068669676060985225146284928068636845325261443578132929538272444624275053601553952191582707743046880732801352921434260437837594004410001500155383035712001355987412012549708191930910274474186150809023169951538145203487551558679963296279561435259197340709453721622477024389531784780333851524268085189532038195780385485669970797986582627894816495438245745417920084531297637201374580877851632419005275647665569707002538124519464898608512113085633518687454802543660502348186138908748256560263036882625921549354743304672152210676302875243956691578468877539154112981635484948309659642267761377487351396237255853682367044299155255517318386339361070821425091498945502717298164512269838614316821821359412484702021982566240594484679419613651814816233888219740419698336091419525608252862972250336050221037142813999463503849664045644408147701352638471680666298638206190633541224200633002898270363288616852626485019441114027882839029450475925585991948164642257836505112278492905757903371340636304679770565528412763785374257570459858040987385941189551371320097979454350202161004443575646919707187431083877420403254974566209689485019905618394497524983568267337804765178001090259379739497432412904663152253223879176328969933535241653894114074253725207640445880119770815976399894252757944496262886618867040877183470382552411817181816052177063605352967149036962147530321303555229961096614744833549472888506539244551909999342940593952665763528144789452540875609103369379661948651039129101467414445321867857807424684074134819547005493933114406333685455696548337625670185156384186740617503235554705277997504470000522075112502595224434595613302047643338006822588009932531227775645368896013262848630452597108748755083326775210674054046473954521452088480910076398627958833683154197335243345465229724446012792548490566351368008540513641813230266859093766817437713644354776550952287652242564165832054010529751645480295399383339577501615092173860245506068022106700156682509376910371992281537026052293047751040859511997687892490527045258192707590674652091728605895959725886041590719086814106539934253521358287995106254054776368794339450598227773097679414018210233161976552474515165765616819596628544616403652532844458486992168294704)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [309521760131528175302454273,3060342538067312797524101573634,302259202013680962824383491,116066324010511269089520645,3723874771756413842449961331718,2069121502376488509289034806377946588785674,1677081660623732617976895814543782307310609,138856393856394983424658633978979756262708556213281,142242649703821749423482039874290363595,301056327410700447856766156,3387117599499919468162947165391,24015403015424706445376282373139664,28072063238211637343650178900241617,128157353850772539725851861,3248636373645349568791164759255,4119990192014934616617689296088,102285487321,3773395996563116707419160849626,24990394841607100896449918491307228,2169104299258281860110059515101,302264220284761710151937246,3773395996563116707419159276767,696981374102783342633197795423546388786400,696981373615817339214514435456319727086818,3477198975971044579,4110115690790947402689037479141,297423793991231607647448294,85080409585204574687299987454724549863,3765460127175421160,85080734083956028188793187924586409195,2535602259293131164398385933552,170161386652041192449024675478735596785,2535602251470702804852938910962,115168029939,22717170371062191611217722778856693,51428123608922930552407256345872382100308853622173753858600204,309521760131556759915736333,490423798213902,26611551472499923282285594486779151,3060338910847023991884305280272,5575845164727580309013247775733011159441878302,2783029452564056233216267922721,696981374021673505213704561492348910578982,3496097431305398786334775848232,4125796476146298153,170825595358313044234894462391166315820,459410703171527897864088878,5263449588430076894474707109945265298449116467,22717170371063667386787811066916149,1109322436390870646735111728439,92082580792,23042055367062242444125924841893177,102316221435188319323662689181951932165292365720896,4017692511425801537,3333066190876323138,33208012773636941131081,5983548095737220752137588580397634440198429584432358305117,2738375504645762398,170161873895343182293637414030890511713,3693299182267182434,82216470230837001786297248284343563964097735961955,4197862888555425124,3050424501787640197535750565222,23042055359808688066885500657085799,27586246187015568027596031718468971,297424236767143568129863022,297422908529501675373440367,4558194842168143217,562767652923414949230000861367182111230380264133012851,20609364655448620215353684926868854,19797969277202149430029595651124603,112484986236,25962752021863400093065538874387837,4089589554484489598,20284846164657877775225630957383039,4149705584528415006887483157888,3060294170850303987673142144385,479166094314860472079503194434721033104772,4110086666977708560419213553030,114094812551,3060299007143878265346250648968,499231972633994,3278961418137480588,499224455523726,302259497341747723753041295,4161763713665936784,23041778062448813420873401930231185,20284568798385837750768040214605204,297428516934245611226213781,701496472120726,4269790724655066519,309522645683402679970114968,20852842772493261547406714966551964,112485379485,3333035376366005663,3333035373681585569,168831915732862106970707444338844282276,302264220284761723036839333,2476175090564401294441648303526,124972663165695978151328805160670423974511626726826,57997752392816078761387,31436747092978616151468,3723869935315049428411557359021,20609364655448620215342686585695662,86177983920,424454709587377,3621331758381477298,3367337155829752786761340825011,3367377053923592952672726724020,18466040698097594087708489798708924631124422097,2515789171526007213897920163289,696981374102783355926363648201103472471514,3050435380791761079498494324189,3367337155829698741366789123550,27585225980556892089276745263132127,3945498561839902176,631625224633317956246090074207541204233698,680623226770473387791364998711780580306406,3387121226720118195213126381032,20852783344124905237880554976751083,420056664649196,420056664550893,3441161375343193582,112485838319,83085512698258724226919848406745394676,681321245199446395498017412265238710161751583904750089073393675775]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4440667446172867657071772893317547032428943164337083056242939399743365988234973923826180764576812779695735881933141962222057658951524193692980941254194697299105521417871027952112695362331516976305124396785849869340188651761347955759324590533052009722743519068604281545903350714801565638455645101967574809464367860634303679826683443425545993094402879665634055530779836011283171540375897194228428147695501811994786222725444102461197331988167522729886670961443032754324484398339975949055008828835903193668849689704901784460913842866177027684297347452956111427479450374738417040446279262946999004588042690901366191010318300235147775058543648536351288800418825330368978433835944739519683570595735126789332823599476292018120948822547311769688062206125863968276252471283841447634080470841681740912186528350407733470491527725075506465828371924542239057508189529037961261225267026177248613255256828813379491161186653820386279543256640236547845498747212825854410786717694071841991496093512672721883300625220323362330798832959901550300104592182387052182568722944833429577166088770274372008989887113973603133323190509614824070973250562280144276718439706479339023757844117186897528944574294528992516075996537030676594661855383886952225408026922560554397225423388910413376894011838996829618267009071882302130499725030909384016127872659498575068753032059048984791376899669213999959970535759141138188672966961152301676356841920230906378224499063370300408281026074466687247527363522076495633849639114515556390136066683806237766016171823366970973615830947058498302464634197358099546725190806887846682974048402657955161511610372294957823700826461417159857473754642428356709974040385840462249096327045355797014611242839393711688719261994829318526292514936768110787359525440721699799489045544779070836791698645581824094584008549722140893970459931344639267406191125579851826648358307352886798123563668901375196249897806982601914329435959067235203237041999285028407110001573208309873479482784288179027526192592603481630236994793770575063640552326838508217178877679005023155765390490624623791435670072119232723797767146568153300628728787435107533432994900549361640685594227376355247811951197359081740997128689854098057420348382197076465644467848964863723392580507151952799271892504150945013768577724229397840864335693174580044466885398849577435042653146811639628033823891032266522192718530361851146331210387510162277969972397688559537768980491023229521965211528267927572718475779145255135532199953279154531707383972595723284215419081843640334122614933999305813044789109695888979428398404727989854015286375283695582465389202172782738004295845134940531609806132929716978803499766912377948253381582979275775532338526207441367837513689252215435135204382966703935157120738841986762471777258327726623166151709233528379814776642755589045423245863139306796215600609174365019946968531383685224476678601200789306252885396313836046580769853301912443864770076145657018608317147705164823714099340753996770517988256585236423130578098106987479382733825266340178844677496636292439942495399559674115297284225128064039518015900240334369754521874262304719597589819162893214107526768628695908243168840763339570077733066486600010137250705544376207952312326940991932806670808690705364018553741655262163422415454)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [317619544443756509734549702879207750271776113807605778405478903305,51026413632771249445093067145551047580473819515984963480727056,6228807262923524292481662148996428828367369481980362239509,3763488852275532122107911450134,3367435083691027961789261950490,411053227160635622212382235,22717170371064847978428319687913047,4228943418449380394298445016677,479175400939190772727510172608041558093419,111411965548,4233834503991013027,22717170371062191395060335170432703,2337496788107304634501176897330,3050435385071369669202605420342,302263924956589384564289336,165508926764043886042577975402063900548,6106198640188549875304536988195314371067091518823635267480,91546693529,5615677330567375313364025981431000528101632780599728844725,3495191382103044023,2416693516041285668915130806200,19797553283407259837760114814398395,8028965252844640098766005645658912374060265408,2228558066716586913299881177025,2179035628851453120297470439367,2069063021212600868154346561331991772835794,50021341574645727362350747905617984404159375833765402251145188,3773381483992360453135567826918,3050585306632739090966399856623,4486062474621890544,1017763809556473422953475637029911326827022837837082618,3459039408103534587,83970065695943205192252874723485264418657853920112139916718079]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 73492358339130576192890452522491174653104426541458603130259608717247885964465720287979453871410103945965818293749919117100868307960302824967125967467540686020993324160323353658877959464468096514978031557853065775542716022646178773589874541271319264395768131595738965177096529522559302689872453714314416020683599537771054170113284340637930769759572792786496480414485831824956487216035314798293838883770555756081389119404908962513778001626072899235501865852374591949448677263077098068471699334885801827550734133951391395917481236004178821024075840979209431729055719025163302859644363126366649170216692565503628008719539248480596425950447953492618390232780188475494930000259450923042556079971744308472345213423592221078047786058048239286159068339065020214145520272433944161190237000358420118092584087987742724171307673957512633558852306071390630223463207447888831260027466386506055138970694022272589987965772094003270216073240829667065670721146261010978323495646622232218022675290295200900167447189908916868498890233889787757549810226155591627894081347717592167455997846662560748288923940070266775645622882075706300274626106709490467362766299494453158912949292622045398184328889895737288919872815885909923159871330665446926454820932037217748403523051237091723475482051134480700804746085017643023313440704197787188741461607508585858995595903324502740817781433335081618468894359157121620899367433565597888983835010449229348795610272131571380458893073954126002880653010170062888049271712636466991816390009852818362275344510327518813577836480066064926255280431737518470131125850669363770287652093770714316712819345098981736848622810896175440583444863262717509179462554731756145134457213613809189786338644745561389565006950151533984551379251428202757455712266229586984238272126554993819393632199342787336164353750204347843626130520019249516182601247354283829147351691828157189706652314195990667595837902928050183913637363792048797545503710046569674783910794865779544967135604332720216790799007556353711856498414324010522745869480277037139614640764425860104681519931020730873697526279291818470136994896220451908584137781242808340441618356895099104008853302797437966161161841702976764495543771300890810614110420989844528814500585002235335256313275664275104031407322673642075006777862591894216343284917583956253585135503921413737081856773309832571481126495136484292505906467750857125345266620332022416477355452440778563465186244431172036918317179409330811999386160545179168527209285003811095901660233951687865330357502704501226498961502870085449452117090136338222202633202617402353637394185885506599427013883464024418374868023440403160797582479393401210656692543356058007179839671598181124546175386997953997894052476037624745694167473722892940136592385441250420738790809034928433972649373846293332455924518371873318892088065486804738284461558943191532)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [760352448775177403994254806297785234688860168260071657,2466271564641623431916010221802,2466271563903321200226687430897,745382287280973152614677593950235101756056219520774455,1238070616704713794514612793661,745382287280973152614271945758162068347577274495054185,2476166626755372306944312029547,631625224633317973171051116414002421969261,24990394831930971973065413712327025,3050424501049698376993330573682,24989077542822864908524257444409715,20690524069714724159100643477074295,6253327192309021433487458962403776013796674145837299184006,8511591988083965294155345464814276636883403511030490119224281547065933683722073231855514052637177,230707052651386461454637845187500472616583720859379414802018984714314681070079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17235772419781949249097374306845913721945898589479546852791768113702587023950265390958046861380747134817063126473314933160255945058203771109810534167418035496993502215472220589427272157324013098808850922890642163401526053512938225826378778357923027580391031740261147909914275485022011874298080314256911147816616053708909174390989346458327357842261542353973965706615373112822692949964958934446749469962493256590765706977376689405048582871654822835869080209124588055284762420714301740214793472822543844369898018571864604619838424540642495015629651657696276417314784031794091786414934586785643901931017755751874342179796303250536055613418033115184917081117398076684462230206462919534689988942237768115589630009102709145259934188879390435537256468067054421817172937481447560177692697365201574322553594882742659635202804525067111442114372067877927805249986673797893702778073469242482331777104770151995369054512270207169111551821291057668580866160577996821113329697258743863911592702043594892723910678494585851831219919658705172798767503064650895801109975150844606504032641894812401451907494325213390627266986461190073870826785732992928745598556127552284615553699510018893297041887136741930302718101665909972410123724000202375595643060843467881318475320396550281634986596447432080000165639558492636987936011186899870581885196066486057801119259095124524145948747222630317514175892671122391874623450665105633051849994750170185653570819082105551483749573170934322603030913054757260772794030187204204843477244428512213271172006995325194538031098582651485589730174012577526127444875805306074400921837413550903029443703529938218936298554939007372276431934104475710765349758270636896153819073054002512309824751711182415917663408744855853836191314005418857465535838710355363730463532487998359065003480802322545022348423923363295510570748309252875505093898407624914237339410334858214577076614699562864657868323530255755749705640624895920317076628938378151190874679971163945095153719114090066577942012747402552803048281590084068188855333829134644465906659244119668630673553814494786162581780007169057162874042657346173163741569422555234668002531387020213904967259690078424346591070561285418861196776034082552978793687475608490427108164003781471027500385918954748711355222632951681485881504966748251429477243176934882671946698612602862298851905032262171704486250405821576679874323389861037181852059361070065794712245846120865295813906602359057580369294470702705058315255049877242307321708941451817405471711287602386611273753644300493943178703696458715196376358644035989259651491188641208675511836753593623165540293447162885982684191898047357527784041909425227751514815370007398707464282829855290938645743110109408186499479763902590686515749855790225975289554954361436)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [90989048740353168043585797436538128001306864300629,4485992093530993238,4630261234709574242,2525698738978848128796262707811,3981632896135672421,3763488851094742327615075267180,1677081665573561743423397839546896877007481,297423793991231611942417018,308311062974120311470764674,111410459267,6277847120962875611662393283971886744369142526807598838419,2525698735879398816445969216149,25962722349988821413427617305768600,420055054037659,169496854338429024796931240023366152863,102284440226,388084079814264776556425891,83085512698258720832358606892459405989,58491954872415863262519937797332808358,3773381488715303467134850052775,10142274492044572466615556252676781,28189975965840198677166,11419370059878419577883295060587833697114272431,2525698737650340288517786055347,479160777565176213654485059894481499992758,90989048723992363310207256641717722666302947734364,126832543500064633332271488888807794183360909398199726130092443160195758815851146254267309,1039012196352529476257968036978758954605517441536635019156545051832792672134814307382329127920,1045430515801306025548239057566327709643764,127330231016539010934528444816282846281748237287860684321607481043999954953995981056259071]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1044378095137040181024570989148777141976718491354264284277805248333205840012469065934418725060669126351390711173519669197646606246842662648848465297861990431010878633463783441150248807280208233380639482633475211201718126237158354607265851763426746629509922151486663510592853623259608899305881015317538886264597761111019573880677460143337976806831798543679523863992945000672970995723289330048024447678973468962673223000964187501237625929876960832174144329985644580345240701138674398796088178915607497771522856014399976489347417768783894631071113289694807157258937999582909718612242696560733581543486521658227230015899428136428684969677408865390879033869539209795163919841918363798169004180963522829956404725472955599766518246437482861662471319242578885204886942077683379827664134915763254459385464531408772139878307792976439691996951433092565106885159657127714040971440612026994063341485696678889093815194936241690940261474797146464336206968383698151692258348898958351175134248585066009761705470357349195251522369630889775950932159885952952658173478429011338557367868911417089070478625997780478492943247466026380840706751175864285022589742057633952882535383714546859046383345376861081128710424669577914725374628923688573682435083015465102559402714215018644532133495425186354127256866217998744343730731358739611990305680777624415728791736331759209038376444711382375363178056834271805557657678426792014351815709474665172683233571153716311654528011373946535307655962711374452005498963539801695119467195676719254827295970733241487252091986215286807956674994704906602328731271516388451792657015971648271963298980624088580566672391673518340936695718369838951116758312912063469122823795459881442277084630523870572438664073240543079417555534382621070944010056246307190440010065385632027062383341773852535923653452974699292585466348911149661167412546006169175464685817578950991422153296629684159055819303231224165647820017681738427558314256891810833472890698887853304892519380852851103560390416053982408924892967410997095610873878966955294691968730438551338264410524508922747058185161846498478220856682948332824702713967492395633701469761222934854144479978783107044619249007673268255588325377293435373079611975481509341616720513287014850334882256540606424105747142889725091328423768789357212582645210735991018370719648597132105704074216075072177165829696552348718145116410870646849997650376800394934543817826492621982423000947234405086883258604526942532028321745172348190834799710962945644435421206694198027918802280074682344982150800276817978839029187874628149106717134835791848858040489274243155005006048977973931271461246860388151009162606373489039509375190871585544874389677829532990562449775357111155994383043455915603435161235956301448532873251730549565101869037603591440757362661671700750725413014772342244367033528228465267508559249959134693158)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11107061611815474036890534258022182942663947420,51428270743475247289378148506462493871982330679820183965316287,4594091650541499585,37634798935377078826179,2466273986773087368662452122826,30830500685095894743743472703780043,459410259945216385786688718,3773395991840173693419876529359,4594091650541368529,409777442459247561796743155757502006603123225145668446776672564464,33798524756785277613300,27499846947492881721266896690431722417702816046009440789318184123072165110,119640661786190913973273213092565234938,6646253694386759014139935945175216326745830655,27747505077724918034507050880021760,424454707361025,28272909933262775355847105284257141950128934475138043792752098224639489318,2783031875433786386051299489063,2337500416951015084196998034729,2337500416951069133992012166443,3495204576242578733,6277847120962875611662393283971886752486917026892555892020,419653683777363992234257175176742983412887051365607141644312819119,3892211644704459556694327899569,3981663711718684083,54446511808498332292691272875740129073008909006260,1225123535858593320781067087074751410910649,763345604083813262575301726434339452784397587064337876,8511591988083843818060412833074601523256684487568535260296589230635532489110414557713117960091134,295011402660318963827881471]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9023277884784427458576762251409957588676451412042223404365448880986329198702354602117030857330800468938641493253801373884123878689878908575696153135088264660314634259785355517357785608079636524838216403094080755872276357281940785817736400014170667737730385179684612899115942714755312772231155032911144590288402058010532444590232430993151013865544033904417838582828449288280056510960779076265580827714393028956292065331265530334757433326220624014956912238129463361374484127499454472725224657202419783025074214471347160768758139190465880082860166032377309279855222793229393020426191590077324088358233576441409384095971571875420198004687266032148552920045630734323387728993961607713279450823834883099206091110692043166317957819930581966770552227481054851274606015268853655478769283046354828731070439946446922769862092540747829466396029272918233118457182887313249441752972959509527634229122261841165249778713795091939807450245853669986430760054855504858706704055083954314249757550530806497073267661066838776507850509059264161748246270256074891419516685806357554093023962540761707227931567926392636117806947687441417765343779552864609932091645034558266219414380684463011060941047561908787784955267550764396495177916417471877744211294012993604062428641052301826961466165708463319856988606147019737306480776914917155886224112483639507576829128347365681803461187789200366872714981395407201867724615138204213795217152691838985851400492517738339726287331753268273014801228367855700066222489422937233030444283614123567663495097371164570101271942529540174014259322332749291757451096359688362794984552703165624629814485213727341806755471649820276920304296850458783478183478518473902749224294842791539131350857915957704540858018849674800865200218559471821031589088853963476948167035058533308408249824110120476787700915137384457338882729869968773962294720286502277004059973090851188987268018307824720060688780648783376911621100143525556108379090278487516573292980587452786230606244398812911106418624083943083375249869306473348832323147413717791949830031280666766207738305168044840310976342106078823919275826627681712959222518546295633642347892440595960204476645532724285440283140534426678520699045669281807048383013606567007188145710519191242080598334423948126755707082780020375812661328013259614511329745749941659972957374743889203941430281940689445025185963662718232199628080471588704064849954721961817442078644109306482193599295547165027609686001840185537664792420726656950778379359781471424417179966538037050112911011380319430155217548176810218343986047044183850601447897952532364526293367238905531115073609309101301675892364670941364789074593405757818202422724943524226696182521426586285107682548973297265985971758933641614682931119536101314053699657138726048489642303596681755772555149327444548392662841598029025273256901886616)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [763345603950008770777757589162107615816685414222575556,4053699315528316876,170159439827960024008608363600770086862,20771663586258956051042383610951633,20771663599557582788661073561958358,231611788816921299045662349667229924780048043677281230372206828734252796131310,28383351359720468179245343333165511531841485575251090149235779016494200820,748371057683245518543980356239236223754303195784034299,1383071053277562002681976951864481554774015]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 12227188580841064274081419808500551520194573540473572938157837750997214501441740673894790997284522953276333236019381564857049546619234761073488435836490708470993532775654010401912221375103900708810394741213123839326128416591833546504389183250853247061054255241188223926952133816573055557120262283287028188395188615576947616409876084806646851054636938428676865344466493597957354101141887960354789580254184382255452373892527460681222364392667282398141175831746078126424682130785770660779563753147558957906268571337344798332823732320501550128492780432460505649596371970428248660007355598459855156150741695731000894231119837737480992766725996242267803397489168657233580176057200882865012767886757775079459772948239093452928741917322332828261852366081693479804493628246141486974848516650732864304799507780086605756753695856492184774786321299055764306952018508143930970552551267602882923535205156915964420855623163747348552904770107349339876047318169951563295245704313810520973971138213444755691664977165038238224026639647887823399146971983490904711887545016533623422923408650560645763513258830148169905130085508555339742579600989153715889626417931232294287219126230015404111408548109098514381066582678914862857265813432359236366745087958335094711991994456802897055020401189522404533354226968075078099340890217091870847307462289910773221670580306784031172735474335962121486311903035164709382673698139536653890218948458339666196312002591239528849098142022842202332838573257703299584681997406704294470901288353622451846580960849697865309080319233360653177663200849160291957957227416424882993182184722522417464452570284877019337085087468317199143392836805287922017972456547450399384314874645708170114102137777037470118605478670195426622945811656792909607809765157455955155157895381222245353636767508426602615052371076900270390290598435159723442302565996006670082837031990679124074291553407513926788520482257062566651153509514412829033117429236433258217890427114001567374650688148669601757844894489566551311170669617034052626688719786777615094707069483030556728393924374714971925159127903058919588794087294699635073639123034272638026729234325746859133554561987430580522812087085767095135589652664738051368062583263574122197673608572620804060644256463347312512103539677933562761219528303298717023142125913963673688477745638983633615483500056468401000432491062567789848750941923691646450840344041682567525682613638482398636178600818038656019415538071678320154030415872192823722201810229676834465115718751319845754968490906529841649913966134042800049271135504006272066161348272425465152718052724927279690418618700803196177999644932034192621525638993989761599943837663221353576817998288093868904050129345132301328943815966696579117392989008964543233284572317096)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [90988870318030775065222124355971631571202978789789,2436561006207351335564747028897,295012731564528793050823075,1225123533180988436930003506373037577386421,90988513440725527050240563934082476461498299627964,6106159723687345395138371590878207188784637230752476871144,9491170508230261817790880250993687138921861403309804852128652991798414810076814957816890295402063940517326977768336799183428986986535782553339869695]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 204170486245033332485836786151241711654413471684771175286753607882295539195426024589197813843956259518430559500709250316123122441398986683023308823585379845588934798457686385899706294365968803648711863464493849436538082952130411854052264594207310164523369869609331251211552477998656978903119641089525455845667873450954096264851297376061355582407255040292016610926446742983788493147382254155044797204025171207034986497162535716082408311124716126302230471505201486806619254973846137441094668121925453150042533739921795991827699045023473736522787552825793020711156410415865688800395367736039757954984319118323935430128676704043388421220612492991572588930696304432120650708311588537310297716998768442600243248050906792640649677964409434829423449554755342873856261448374409189515375104851572168336378756436988966451787915518878636108309008943624756000660141970616555965913177496945597946155627964470438520716327164736207715672146791180659877005203644640935162070538971456279348317016637754440767862057033151082174395682248089545569443110369642631950371049112077591569312215009230261653913397531678401074303059678888190784581721555216309437007939282122887818762156592636698812542020273872920145114302403644912423550383731477806136883699270529350482624175916353767577661060090902171020835116610152746999587726624046695658233398956899807416353345485060153371490944487454284194136373088321123631295341127100800080171438540163801317103964741842811654100412826429470565208504030615262059141034706016244235935294227559976006780930229362543935311438137575381847471715097380527284169877144541826077015555636787301473194938778353049367498897876091495910325340031007517862362270466383435586934939051177905801653420380476448288279113706705828927042003466886340917124134764220982015418842582812329226489854456366616013196140591748724562579611740991460570702072155754739843965808010330159342185451836475296178320432303122941477963722908834940478839612073075105614340515371076332454294174933447686796405352514067532178726863023306144950349177441900230864466101984426644844153502393275455479643781751366069519096728335460934650578219395219071788474169518319469031987824311908420285404702088385642749658354594350151961276572364767747519147626778258898766396563267529889734143550816413667001809002837291435357122830376440335985485140771295575283743389058060611602179181427839679818785523064891539756263126530561305475537191092830424753239431545626126130648850275307277869614391965677930840437920998326413685443411063057323012720867316538983950013145331492887384409548627674092103340642964899061500289908574496869173163841826963630113187421151710138481489167283068911848552066903207612497441705330428183630085263749344749656351842810704038037883401868284696691577518314873791280755317187166388)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [745380825645427904679977000823905323094441879949195869,500952142950795666339925174442094353857178,24989077512599571790140749417954057,2337513716020654704630604282636,6106159723688014537291002576819125296977354772698220641235,3477198968454855636,28272909954657347756984326307516209881116929505178349676697590998797532126,631625224876736602602591955867212171590624,771865216302049,696982038960229571456249568694909457447928,309521760167585559623285755,204721314542445370544294245818416315390,2535592586410618531089360665599]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 30371798640893868472703039093844322888874936053463734652258686780402762941572407672066557220209648616977076219078321552558344178253311444927482336062634289057507661177997379038445269419792664779203641814496409347763950197921285959880275161194383825341591325703450045302612877573579089304810360864560874166255689010218007955458517279771868627030477051588904906261963893165328481455202757623191230492853545686701992476814682904411837118565089892694382441600320503690721727712447117781641009116218864118860932198656064666689342505581030410685713916767666102076334090270531620659622164182371906585760315602302137758215717802832303238510284056336168896716315599759176429872303247610433422013698201398389490317050897016176160673252947563281197076961539389512564713101646147400754047409306963428868052060231418828755587386581418801341737879476066372253091995580185162930135693442092448325794302239629550550559154709797026393470596652882317416180588913131829210905680577460661594250134029473760475420596011995250332157867751639397375363581419373558652716091863740732424406069654041545874397265009030332640961390173685263210317865190543405231739324071917916297124137807041864356899471089267646294156255164574616046820690471646851791106292085042717514475613796809373055245355661347742634172126178448541273907473125543986794477337253603877450870701588490570578064089459581459459558137389857607390464698945865444705527525510579554302534242929418062820112353383510633958019237435530984280112617476129949843436362158308076760637254694115350186032026270694152011509761597314504910949227713737479474069795186765715646549180365696614903508162519578854820736645853288856830489878002803529871148060696135567231725213164346361567301097479449446707477218185201543449872225054229997169712583452891238606358438260079230484282051967471097648609626205046846090626105047175478971376239292685658772750307433828723954024366097366659689382206441230354729977427324046554113597880213845758339050025208472531272281883247406503345844482446970207527048684106550879057798896280206910589396638921847070967207516131059867035085934945177238808847163062308647162062150851372085901832263395426889622875662382593630399377907353495325353790022603697684820431245910593434702240870280651766636924770552942655267221528881668917815832959889806272275365676825261033689197457942659811940217711989576588019734175492348921744406729000806211401339615603951313285235530697486725796875132168909950110967979668335867849090688524095015627120495550848924772342929306193501177184301821429360315472001518501441149211029717700972400880650975972998126280640327923532241987151867514727576567052287618806201694152633351707157633324957225926537115236638461000980950530766881517746322726362798531115226718949769014962376531546406813855440652529307786)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51428123573018220051258884775313342402355031683814227879181361,309521760167585565529914437,51428123564025600253542034984576734628221476529003585220689053,2436561008569309299498160831647,37045548197671538113697,33797930334414243970211,696981374102783342633197795423551758417060,745381921771579679606407307320989194177428567690230949,10385831787686507598857894107954345,33798524809561835748523,277818063068333778743005314008912379055,253228318989209750445144801313756429495,295012141214655439283829944,2545511824679017999915545672914,4486097646648442067,4630261200081403094,295012140674186100604026080,2074532124689694500053826706019059199786279,81756933690058687489693772617561554219,2069001871613439331491209910277582359248174,3733767407458171298338078080303,85080571874225819489404729243267120434,11463971509059351522727473240457350848887537026,6302184445580132702451734423426964700162155073118816320939,3464762915131260011469379600733801740988386327675174360553259904155105,2436492093598800619553667464675,310729504278554814617763301,2436492093598800619552056557030,188998433325693588448548716112045488793246054651730832572744164597185511217336182333128191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4258928868688487129761981689352559458844137414016521353324327878173337233016419840372805048409741862253254361327151289979136820027608527504402141627640579490565306634768019688315476355690904240825550655702833770958964555285242871959260885081272835338189606136258817233047842510146059883062020441253030350865559991787352172636266297257726966789141222282265774222057114653372543121810121740637613699596168901408090345575485234587744788067689671773290118145656555655088917629194260459768762446958249913990613807616730806676907447800756202212672638558192054620004636699648285382504626287416205898788843551046487504359750567021866961877644242336101196435653321917886861257990372715393290363163560176150623268346135973206847744607509159724829030706978733214581269953296963652332119671211682823594388858562559792999630031609306528171260182403489871076779100308560052705384899662544628682251845666203488206269134656465372935308253633839062706280661711262209228228335749861489814220951020958271522815645411560475186242724202860915958777021369351424233939482567271779113797808268883326478327039492425395385851138957257049745570968768714159549152365003342376194391847459944479531539219904572824089091053741268880670146080431464999799502695168046864529756478472336107906009034646013304487855670096348579301196496342261551691842776830998678050586915754421554509746253765317195033583181580151674716082540026916627581469962359857528069542680139524819026603931022661912570059862343557034521854444507741137978319261171117853261771564959398626210183270704021307074640014216579481022335569855589686121892721669872202246306414584642700243924089321635657145059987525241526693857789312040717162787699646638473604917408154322219358001172661220698752201755278572384801815980764793366531074028401934181584815306647498911644012192156512235029451485533776908301159330521410107571059832833111158580930021132479591261495261036443446469687393061542086606207334651592136519073165178593128177831329015716368064655491170790934186161427449112339559141330474613678235875838181686144701754929251120242449076262415447846481072373110550346106319616313194954709057391606366335849685899925568229020339663650412220685066337624665318076985201594631763360113133686800978426565348113504527807740513410064695953062716586613204177420894714682048684676935542975025857746248849997017501340515140432678261519687003928312077950102674356509125614523480820888945901361310140402893073370165259225275334559621504702120629089273462278861452064045819435115229592013211000375254961049085478827779395790577841904713646857162268369128744814984000848794936495866680364378071782153388069093635169018491305455774264176103475827543324537644620247296278649053683158658911478799134736934872588075044863109185351339926897837435049371086866744010092962351791427654521591425628162142358431557497691191170791771528)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [459410703171492704633405026,2069001871613152124565949701737520034365028,11463606700442066358888780981253946317898137194,85080734133473633892297092431633596015,3441161349841501808,3763624253738522702411987828337,143572283456779782751252831329688796788,9220139765931151840658816836302365411592939800170072915578,37931045989392084647548,85080734143412217483144067690113285757,265994379336696616186166910,27585275496949537648837711522053759,5709649634588562466685457512686467351556275840,559523178504594454003852166619656684156598879193098252100290887485,170161468098633368117965378314683989823,2535573241531235173581372374849,20771524936974556106465991807516484,680645826161618607128144934023746280013639,19148823227540670943955797674999626,13738653004368069522865267968361663396355817297,48111000214426741817170,106577575763,37766109393382189227832817697664694815695787826667848821522275,10036533278838009169323619082479575279646457709,1225162088014354879661986576022204580675441,8385891510895117420239776097077371509561671554,33913100087572523981766689873870723,279557723762320273594826892651607424859612680997472431494563744764221356556192,112546733021705948384477579415390457882436849778599,673538884848700390495872496288537375836680875103895474,1263277701686180776856937115791540174503875,272026167465023316925661127,916773624162663786469884400487135565115747328851057592467260692285374528966557924612789157887]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2130116280053504141811562508083355696381289585127593220643709467271415805204799265594396676175840259555845199557017228008758120262835976465675781774997561057544614428545697769361090898397735020098967310045280786269521556607333926812076938406716998344697767861216088739745728603422199646869624064293545374821231455416424105470130639649486248931915226809527686449569891556495178396444217770187031874473565958829789858053719085318885887519457595968191820849738390441880685647202262177417435733719157695258520745100107514357906900010289818758170296649290361452270047779230694596030148149205158656725841335615399431168368433078502453593791483410018896176015924261023152221684413961089755147973385283940455343446235750658307398184785776095912959721468454001876121528023827587806644243944374183955617620803593523307703675534395790263878767848142147140727247314698487152608673414920112810753252630558451138567379919680738834986940100422000944799374334817524956591757000404247559715727187611169765068045504653987900940112773538342095024019133378848468581018552144863697654483201099321385674184189907120867787156182077469928876942556725996976423016980435810779942336605073080325838448434223221020824788212007787097715172430748120768035210362615895278066227309219519854182564536077085657784353528195776233536466463396771675594746635186634805075670911361876395003975235916819543879863984095849387168296885531450806456589538735444482582684358931602958721415659754752071491894158453531002904471310700401573749191451214223322910309746509115004369801510680740100633785985975407900717918655832543124712979982077732064492477998207129792456340872433178455618832347670274324082670535992821728031515083245944971470213162946374097245086552753095696056179503747634265535105292540291250165900407253091682080999760181459063399629524006442438205855610147550176504401094187441488641429598836311230203576084807163610394072207207714252407576433823621298947398978263966183067605934346564532479412761374658754476388126133269568566991347545978316172981532267460170691511562316238301994716637675285543130192328817783053077633243472357316037264892892332516892696830925638574280435120773091307950978867420515172226036989613208083173173181389129773740316029387158917157676353718764335497081889552748619780497864836711710459664028898913764842337241557185411773956288271759091463894496618187596842260045991447460882696612425109534723487681236040488986264135726714368702415065847699345936328960600837673622471570368224477449338704511034240822846804942645949886409260732549299146806250858841181706872246301636330202166775998745986687796431347509380636978779503010157978530757640772951007408497791274293803242850386184904941955103354694356736886830527545652022724607178432425637868161284359864660949237465668805944368880156870499922594141537691455902768889306643739833)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [5517630541757372070796532675202883100739877966892515115018,1198439609895757129959416152077,15741031743762769914179833382977550,631625222361400860412625312357990850510863,31731876996959236309009,631635857564570992787922419908449389166612,560818309382165,552017921392662,551978998251544,4522104467393167385,560818310430746,552017922441243,38655737884,2720490848776896543,3441066791841644577,2792548443888697380,2792548452478631975,4269898483770998824,4269872097102544937,4269872095491932202,4269911669321383979,4269872080459546668,297422908439403290253017133,229723062540984056469471278,297423793991205219368386607,261155133526670053709987888,538792911585330,538787542876212,393639659978806,3332778084201676857,3332782485469413436,393668919443517,393664624476222,3224940212033044543,3332927621004804162,3332782485469937731,3333057389415514180,2684259734639099975,2684468648290828361,309521020027724687729770573,223660869926533203548225618,3332804476238839893,3332927624226029655,3332927624226488410,3332782482248187996,3332804476239364189,3332927621541675104,3332927621541150818,3332927617783054437,3332927621542068328,3332804475701969003,3332804476239757422,3332927624225505393,3332927621004279924,3332927624226422903,3333026603089936504,543220754497657,508035310174330,4161693307070857340,295012731618618159744041085,37045314008274439389310,295012731618618168333975679,34831632582670418067584,309521317409705596817260673,37783111678449780801666,297431763849446150641565827,309521317409705588227326084,280501489100014571170840709,280502669691635288582144134,280502669871779273676963975,310731423748648021931376778,35420937486735316009100,4576185047927898253,310731423748648028374876304,37487801487529836527763,310731423748648028373827734,290177175949918905036095641,280497946928769688545804442,267191054518403959171760287,4215815705018679456,262354761052225875019612325,3909388385118863528,3909388382434508970,3909388385120436397,3909335602118279344,3909335605877948595,3909313611885723830,3909388382436081849,3909388378676412604,3909335605876375743,4630186459330003136,4630212847609856193,4017696910007615682,4630177648204595395,4630190857376514244,4630177661089497285,3909388385120895176,2436560992923785840925771284682,4197574774363537612,2468130936211652815,4341929662417748177,4197862853927256274,4197862859295965396,4197618762345890007,3549056429096976602,2535567196015630295672784437469,4341982445418332383,4341982440049623265,3765220415117738212,3549265336306254054,3765328172625969384,3765328167257260266,3585294136009572587,4161763713665482988,309517775202445088764477677,36455018197915733737710,295005647204097173703246063,280497946748621297888280816,21253189493386390716658,4017696907860132083,4630190855229030644,20852456486847069137667561306669304,3765455728054518009,35421513947490841575675,3765446930887622908,3765328172626100477,4341929662417879295,4341929675571216640,280502669871783687829602561,297428516934219210062250242,297428516934245598341316867,268413411711666180753932548,268409573888082166671753477,36159041524848068870406,302259497161586142177214727,28042438072833595490568,2535591376155876604254878712075,2535598631629922379988544405772,229722176592764179304956175,309513052259448694551626000,309513052259431098070614289,309513052187373504032686354,229723652944902799149252883,180149428415662013641703703,180151495297745374243766554,180151495297745374243897629,180151495297745367801315616,262354760872077488655483173,22286297262096659562792,22286297134553310740779,35420937486729947169069,35420937313007109980464,262351219097215336421572917,37487801487528225915192,295012731510465797989482809,285338963446048150155313466,285337192450530682981466427,261158675986180504375542076,2684437861965250878,3909456569066864959,112542272377190524006927043988966132350028591579456,285338963446061344294846785,265991427100947726281359682,2535513995013696441138833277254,280497946928765282983100743,280496766157000580476977480,280497946928769681029611849,255111979915791469944422732,4215815705019138381,4143749314888057166,3585291937254785360,302263924956694953518252369,285338963446061359327232338,199496669594750504970535253,3080818402728001879,4215745327683518808,4143678937552437593,4143678937552896346,20810305385084497084766,22876593072465030005089,268414002007485336626479458,302264220284744117965898083,302264220104600132871078244,37487225026768942121319,37487225026767331508586,37487225026768942252397,543190959210863,4630243633935434096,543181831356786,560817236558195,560817235509620,560817237672309,543220756660598,543190958162296,4630243638230401401,538792913158523,4413960886699573628,2720363305428074879,2720497454436598145,2720497445846663555,2720501866173317508,2720490857367814535,2720490857366831498,2720497470005854604,490422724477325,2720497470007886223,2720497470006837649,354083282633106,37928757881468377678230,267191054626490350228652443,393640733786525,4629964325499453856,4630261200082452898,4630230413756875172,4630261193638953382,4630190858450256295,4630230413755826601,309521317409670403855237546,4197618754828648877,4197618762344841648,4269924863460917681,37487999839428291084723,4341982445419250101,37487999839433661759927,4197862859296883129,4197788104585789882,4197814501990744507,4197814485347746236,4341991236142776766,4630230407313375680,4341859306825859521,4341859285082587587,4594162027876663749,4594162040761565639,4594162027876532681,4594162026265919947,4594162040761434573,4594162040761762255,4594091672016536017,516831403196882,4269929244058337748,4233830075610841557,3008767426697642454,4197722126369964503,4197744124655583704,3188915809838973401,3188915817355166170,3981393200988176861,4017696894975230430,4017696908396806623,3981393200989749728,4017696893364421089,4017696906249322978,3981393197230080485,3981380003090547175,3981628525200687592,309502720425236019299500525,3765455743086903790,3549129003306992112,3549265342748836338,261142145667614917404672501,261158971133843769156977144,309517775202462693835424249,309517479982482315373724154,309517775130387494726550011,280502669871783671723475452,268414002115584923433714173,2466242553816513799161712230911]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 264939337690634336926322576531562938235362527599329820389379345688036909678040852146179998252571676902115257032036131194012435031805246816536899962548227616468893146503194783038764497814195529863803606748928867099517808964123014989568994916438379928273604170565209459897702811432064956878990703250058726171734025579381613209644090392699191540558724669470627975953309906604157121279256324094932914484475389230986928200463333493340829837060032846648600823192451656697741077851657168142857989928986272577818256610232609912034303926265180463936585975956400283225621496736294685678410024496820851915117341867885340641829682710748286722128529759323774836288489745780279089339270130699922827287353675314305693277375500152633361921792793418230846559552398048047386656555896988034984599050404151819425995585023224467717053831620295068160406124367993847107776586144773596911011497792855939567257944094170544290962577720069108430712891919312113045554771985720237320002207182932748242255441277475345471198539912726389992666884106634059595650901681520459585888450986913000282906932143850082494735436733999148941397391122685729797223093256299717176223365034035795158437397211914238793928487723799837349362181961332622656249886927889164381615103437654419346447295166208449102793573153963722565313771204557902270145916243328827478899864065494643099745622317841418283958263824658153640110146620860860079449785090381623606608827489913963289675125751499159708701075440773012935275410856091674064608773485263889927278813365086346920663944083309668010866538402118718758374161981313825701493711178087057180136203356297172873031027860459039440630844752634215388929434398084952920491597769169605887822283252483472001099527589550870056880799943151227653941791882986025928229355600466951602763802382398943463949688719136721534574792898778328677469912183982258680659670146689825506363826644608081874701892988951617049132238430499154759909512734860457069432455112466198832524554729914076286188904256795796449109592910612421905228906927575032303103075416861945763565435730615940037542657979763054485377681403308349983724525492613776874149833430255745034327938848710187687842794984500814136741355915062958036850912442871282357317430018690252092384565467228312843082765541782869313960456989889595743069057642415947256292441198413307864489859578392396801295459463873028879771379081663195001594743824520515350710701084713185190707837817741345009098805207698004358122916956854655124622616195321245257229151935879989193782356504988813857764763834925280429573323509895907137369149098988972364297555300856664318122792570828637275350777397781870439121972656408446905164209953556966385555331861396936724374494829944272415124312967252828366754217953607672918715964579080959394979630495336988965450242541009903196438363829914786120182624704034012368527503667279936270118638296436204528748998296287906237549543820079164249461415376134526439547896561530302556862321481111510206661973659327141400121374934543314693340061607244019787851665021345610095618791863472880828955366939706412974622194826868680381549060037230513506781154052112534690903972141713928957053030659473746941087426528539336150969427321489550382979484086244890469243087716574674907557833171444453964162653723874097210827563695889934642335780990003666159782751344960235037917139985466819299357552002381118176375178144614258003594120546927641604099245910243775083802944167126188289097958316276066378400642927534603548460457346512796718812220390092322771057267543594057559624900520386351893920653579938878991632232956205479563642976918588851089646205271376045799618907975290415323156670475408130278129214170282942301281247366944177044346264634224688532184007856507923130485584985041151047438794718324062258960842445558868159008287530169480157870674538906136211148622717950461681145634837429569734930208984)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2179035627817300534069326529024,4143749314887598593,21253117435799869374979,21253117435799868850693,354068514882055,354068514750985,354068516061706,354050261139980,2900637035579326990,354059924816400,490425408832017,354059924947474,354084356375059,2972595670350053910,2972734221700448792,2972668251002782234,2972668251002389020,3333026599868318237,2972734208815153695,2972734221700055585,4089701713528898082,4197854075283456547,3188867411731563045,1862037131187233827845021942311,2612389060799119913,2612389069389054507,2612389069389578797,2612397866555949615,4450046867449528880,3765446946993750577,499230627217970,499222037283379,4017421998009041462,4017527552736051769,4017527551125307963,4017657310945821244,4017527552735920703,4017648513778926144,490433461895745,2436561007091750048834761015877,3440890868370457158,3441066791841514056,3441066790230901323,146294192876287137892549198,2535528502124990996161800454737,3332804475702493780,3332804472480744023,464018068947545,464046254801498,2792429696632898140,2792548452479615583,2792555049548399201,2792555049549382243,464033369899620,3657351731121373798,4233830103797023335,2720497454437581417,4197788097068679786,3549265342748705388,464046254670445,464033369768558,3981522959197946479,2684468648290959985,2684468641848377971,2684437855522800245,2684437861965382263,4269858886320013944,2792559461285118585,3657356142858093178,2468265085220176508,2792555064043913854,2792555064044896896,2792555064045945474,309517478973429688373101189,2535528505667036074292213465736,20284588632009403533236806792135309,297427630913871382463136400,1188538507285305153067875582613,14280163384815243321601175026549401,2684259734639100572,143571552982982603536125794335291359904,37929946884537971360419,2139353836087882364922662503079,25152079655010832290711485105259177,27586265879205292035013291006378667,2139353836087882386913431929519,2476107382895605861988705387187,2139341748011178581260812174007,27748544996928303738858237084254905,4017527549783032506,562759980039933318798444790584485702141434167462347451,9857610006294461353240531360993713861541118653,3495186971437515454,170825595031423113891490858357258207939,124959521157966813156337489780179911365,15255103658602459515700996044234771974249464519,1677081660623366113980497053449870650262216,222460061232799144765309645,1584714380181513557326854111952,18012958763662678334740471512711892,309521021757150925104628439,309521021757150927789966042,1862077021163912119574709813981,102313322256600205354195938239780006512825089671904,309516889110017674211246819,170156437417199508617318580029377233638,2139397364501550806588255912682,20690494356734156765701078369747691,5983449309916810807287837498557264381515725521234943361772,309521315175629869766951664,2416686261895963906239368545011,24989760928045218338350636645237493,33501971603150743552760,297417888871136290891645692,295005647204097173703246589,2545511822169612144587790500607,19797969277193294704632836549919488,27586166844002296904693072131670785,6277664503039604287685347996037255093200144363700299285252,2416686261010268033105864049415,20284271680684641729527246727594762,164174911327234716626080034153681044236,1290475696102538911200931568408204345262862,46773628239753622260980379156793493830477099713296,138851041437946673969422484670205227926595946038107,18466040676828566872020267381260389342035723100,18448960055855536816991,2792563836246082401,2060145019929569753386556736355,20609364645776032742297244255601509,2436561006207351333363304022886,2337500415327485289963475845992,2515789166655327976968508687211,2476166626755210054181551752045,2337513704212540490127936209777,295012730951949058270708595,46807490006053844152774823177171414938531555333315954775868360,28632319499235529212874,51427706602503035920319765025919750465436438152745651614827469,4697656368543311799086148660306241338214406588922594787714446103106960044037110206945392209587344056647992307,8544962709956185689535458705024817223492178298328760405809090716198876393230226240319321471861758,2535609509748491433636311090175]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 343924871123975106151056292301479938297643217407233434863998776498950618660717483198861873996547107007057218157470763821199090914169465360162915744773314700099674400371466799883394861202129482163777127432336156707945217334026122749567348544103511616653643939330013363592534997621132257621379037645435551535447898698222965479537152954711637999280070256333623850010212870243935694984473031953436543557798821961354810235704252368692869778766554191012743532978861210819245867481663598488916569096154508297204174632268634684135388943064761084169548385840150050158502500963816212206664470066032241571416770836776145325461419430167868213669568186848616800463758632309940295327545817416876228176983516511372658163071257279846654258839233156536842837350521780408427848724245299575462094950291752427495672792847881527287225810123279936130901750114667906589496556155632733696196289197863314769603117555568254588248068884611240957580244142065874969980637174564037745706389820724461614092997222895720353742191367655407258849805172640293364616592345671349842541701134917586913192067690918862111755325526285025765762296491399308048535542857245744799507378298865335989105719473612829327318032041234658559472406692758779639984569094003459143302383998939061755428974644207477239717996572678174107612345890438037046416344515416496019993416437045506800643908382330436016476728335515720948052795960830734964186963838718910466723988225495906076080383734251043038234484242063785294426543378532161310864201808214217675493746834343683405619009375128634393713456017529477802763544341892063318216816284685476255385244788894220637486437596457169883817712946992827440584439477288349456536241739471099191753725983077316871328116685361984332284816506065936806801627575996503465448333915803246004030050337418069767079005607764168374501500680993232157609590532380868408092193204096362391606716189248637944961604808238537110947349111540725590121557167698990919017810774238854832611038492961835655894076683081004633110072863277992666201099888667650394362765856792504969369773622036356845575871263037666920665270048498273616670456823911836903718874325862447581339557776947113818948687065895639264216672717537505072617917561253350589328848931919472864249035472739499768926444934172088551546263873002073186350711450209029510129716784987446565042917666357185829964825159432930016316142732533930101448882046301360491040942091898798509007941047446931098827657452150763042585447564202627715730851385589700510429704215039697763397302945010420672442208196229603166055967138073537382167305227292810851751754806312328997087879421491217035214862772068120125698081751150324059637979030112656458549888224065529957273479961118910032751931715403801504498664654753859259702800198405289137442863405220721281399731557782485955039184319610620436982723563374371412221178683657380888617259215941064528585119752026093352761782080643352137671144340964739384126202353103401231446485146939937877322411746153883411203384077241243863062076111913082023910219661974156438159676672565959122001074084666451387048188885320834345777065056267701873293360903612805015124658031987793046565002017558265303353661777404181300528304150740386982567293859748853011651671843824131842766801199288676269744030256046882967892338988778910866327062502925020700669)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [85141837711186846330475556608345361071616137020557,10393170940883753775425745662308914896284599439,20852733816849122765964839919568018,20852842772493261385248510473323668,499224182965397,1677081665330152987274858513061011467814039,3050507925786211370339130590361,4269788524017271962,499231700075675,309521315175629875673580703,37045259718771126125730,2436488465935195234675234456741,310729504278543811982148774,229723652836627264710788264,143572121128168637125428262566051464364,37930739474106957218991,2535569604864105482259440485555,86237339518319464661680357232770831095844862084277,170161468068920387845521461627902117049,19148803413243091079278922145088701,1017764174842636208772906500187490760279244297497888179,3367348039703904180576147097012,921985394720277007205729495611702674375477158354929091,124602292759677962501702576724245214051798429222351,68696152799715835913653452207176270584693805336027,1023668394973205581730800401966386085938656,1677081655106392281731021973763806825596386,2535567187750768374711600236008,2535567187751218787452505572845,279557723371373066914469125685975147502310036890015964234520941460859470530033,1904773560423224051975004734777478231818269905576426464449564045855330941038020095]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 12010893846334342662569056956148336172383938366969803767090913309112650937226337992815806755797960664844446061985752350753359637001471390241401017547942506909166367683006860061537104270270242343911834668228044956760410915725420466559677514760892812678099086586759022288321689720188948709426849963975539277729472543530370738066428627519063172272949496779122965430603222753216967324980744732841991417176236268951482534300382757610736266039122605218482866461248854348652839385252558473633523221267202755791084298796331258113279092769359270360269707629113333024751488484987736329145272321280064615585703396508601798930585229624686615981085392261863490366171201345236042185642606218936677805453631606128528902693397077333848404445479630537235065230789562728726498443242059468155907679638214118863446306319890066078722861183650376684231939790783492872541945071718064085607037731639957822393979178482079541441148183672768186901329104551423151935882415448036924460689357559786835569843823724637421554363058783416514145653612910423367779937757365589095616988922639413702141262628740008117150438364483942864500993293574425689164692033970089746511471094167249503122203764557544292676202626855509223888971606659364215676264569225339677580986255681523434195059195378768075058005870309515954380289349895795054375074404975169160677551912770093854611284421238451472777321351403428782650254022521559186933737304883022572696684790314208038716707272463855669952720498149868176171714832228323403358225981806426175410592077771809143557635163851804943784578327744109949412828247793493777854469073325078238685647517635359435721739323537670568258977477266232495585703104753854423001957246344239098662046335819408192435683949267908892592045245958396072581448002384926427777392676492245746474544435688116393752676818072572748833665409576685189210095899548454380614732995136578901069341290110902527306869152251255023258468410697047878735464824732707871583781928661722057611772841632364583967325432788661248623293104990985757221383557831537851447092204040790643508718929420439085150782498371507243981307187433731524938853344547932229279089113385016299792843436839602989240556226269006396136713298701426674184474844704600043432440248841480591643350937114717280075014613673936923455783019892365173082661679744961407207355919239628075217796548707465347541217411432279582249192480777505810944315520973362461102286954964919536009568015229492796070019710526657841230374986691530046336139736997185102302170501384664876816413638211970766315127530495010322330515395943288044908253516888817114626072878770990633529136913395861989546718308194287510188153968733710685860565348540590581394188202305837476708002165259170118245146355945620223245329388643412356163146453774844409856208262911510435162380087104545549768155650730338518832662721479315258498791160317445436421060933323858266206051113676)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28382946914438899754794690266371996939093180872646148913221341326596687367,112545260649824537756445893344666084090872527996425,78930366266410857151555290707096860477438258988572,1263271712451705437386146775682255451604514,146294192876287140845897251,5296894309534326237421302295454581142052578175877666063986,15741031743757899559373601225590388,12692512971774623499897,490429704357498,225978901637155905775742279749244438140,42387797386120158570005908483712813010397959644793011705398938,3763492480381300689674702341788,2297889959076888518377915172510,27747505066844585657975383475930806,390022346194456350609270593595240793216998868640486843416563697341,709446515007750303247276284122909329293990258149050091,10571576892500841641210950256848841464536811249,267186774765672669846882034,159525210154052986288131358978295777013,37781093810695121946390,297413462301160506066224978,47410361491861041933056953764092223617214335599699086138820537,83086567383553277967349205425577412540,84775480938386986821379073150422577259112878589918,83086567383553277967349205425577412577,1238086333625758386661494671332,302257726130004669184690149,1203321533971491864408358746892443079821289,32910720998893570082794,3289501879074504114117036793931038902038411280729851254218926764738551,213515960687197088071649213685610856504901149444086657484162265942724010723327]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 69505393042900716518184419288379007539187397301986376231517514880980848399658345706590535162191146939686592165017297728577234190503491659978203272987249349488957064373708723555555223475999184056394508359679714002072569361505135298186963339646853851018226114809567703056025893321118957097619455581334523357311745081171465166230781535665862819709857729208547159338212678390736016161313377938070260200715175603105270015512913783353981880477526321433498809645091732062475228290457585610426317028746015185560716871323733605018429192140813314344090984543441770870483498781731054362211308833863011470275890361379792505282667843564076557482752973914543978358039068457702457975627125158178603101184884553449666643255555409231891824104275235751846365405587829982960726892716518017634019909579205497248685814140890591334906420374085958265373371731851751738270721928674223835656948265211086036261276396668754037932335090951844617051372551798373397763984267075850821119176168812327726491173068995553623890901694523137458030010331715120787994374929823521367243323679115657069499408630534279213277114093224920599605172797933687638546921918860920257081033045126168994074241343283269243129727422764788818765220971815211487157727538972240825941639486629814472767710130326149912086632010827847109080061994392478886982229248295283055781127868463846506765777542690268611458166253864185121175528351197384735144675821070932553181888406222303252566167717666450637640926802571733229216099504387406078576518280239372337637901152879432140418760667444697895359850113040097705839317732711293167645858065721563091265164543970076333978899283138924374767744806426565608763975606932198439632588020919920991792085060655669303700649198377420461549082071025199602543400567780699322851392654396630675946493237814666490016580669813190271359902289978574172269347101040744662973051115042001111843711071356339533292725903092122018979457768167604406327034863554563319248169585621755664812524411947458564829693292774820137005163256280620832435947257676017015359371205549414840383824274272002424195540324671369908986826726281251799395986915209721361971269033334599354260209505368441586394603850711506061911035096042828670709015378071473458851816055384734808715432676512958609314556117166943870722293664632918489286569893889055810814420042992734284628333577686606907035660485132622666624810316264893990201553752407843218893928038284960049662061836388278740056517474011116982654843845528454106636634993941747526830261590277995630689218497910548547317356812625605019837926228053186954461741935826141896979173121690077426421567765617185665708788710024993257865633871813171774715233230961593454785893175515409405287358670162856616182387169538436974410843803619272126325238292849681414255499120074544904357061753849822843307589967789849281316342459350807087880691300913599004421225002285844976598001292877902963503691332495974617426041638472)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [5395006925838729018432388209336151961474222332335964702767,287123632921345234632557280014118963281,84775480856716558681521897652260279749104064317657,11463606700442066358883944834677151683385641190,1399366052300056928574700297201800742619372,308303240815899745367836952,17858051731749663426846,37488053876026750945568,3763488852275532119915599120674,227307561507590845710134398622168697153,84775480856717889532358057003339767668428227496341,694480739178222048720731256537711393185648441222777271,146889835689879377979535979845268949435,583712067512709129076918860597435524807749352117389770,694480739178222048720650126899296786305776675084585419,381794824388794149436287169660783076568880074442134936208436120063]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1365561607964579457333454910600297940710752242182833795707818108418421853707290214738901041184809331280926254403540129689283286856162744845579569445894808069023167022750122151341944293166901671617703496466785991954387945179113536384790042431452493223443905632225078520983865474070812133783328302924810982019843348834068159237435004645806549937965034086718057498545813601957424402136256624861961474910478506754494778781752855906245161748806056343059127776611995835290523152742282683211785070289776068500653420036902243493214252590414625969676260073048199772994176329800686133266204743980143314087699330457314619871525044794786837894314106078537611511533539741805024770858843046455053457409635233248002905695916863244985983997462703626027085920693802927110909171105244830072809152612227518786638043494417884319314938793999117948091963447765904954139076515018052680661885203599792460110485628822445070211768549293302094226059585012993443359777405547816028643017820946928642341256883614230823366080083056204472993517325652797694168852153498390353834653719913703916625203942202443085870420674799258966962888696370550913688602630523725452049972645774346864814906732477978690412568933375644216612317056965514119834344684661264350653121076162580820288752865262240005014133698122294032196787572814962456806802583972192200891090156812802814389702245866084286822414234091564338298911842602405689789918804258267093275308676237072733266814367404116327642671166617255820695126243398960158936403982542082421772100290564911753275012486746680872316939837945785433013855290000621289251047507453146954407993874225028500494781298907611304835854810481143552027605731807931889964834548552405861369377550376417126573521665667513573782430265620647178936438420640553898814059372068379626412004234501897458334780933561434737594052249047623331196098950149052656905888339733797646285962877733496288115371346742409317475369025667263958243971113467380844593031707752755134385084103535414120910374566183233433108029436088486210344303571746366826130509607079695885883289132648257623295066546246792335337921693210311702281908869617675229610003123268242694162185102032611321499754034613381439732343382946816786601668684390736066983417300358431677868035168297933402999422087229851169562138629270125242197693003341959682820085157808847357875965563162282259984164048187586366990394586726241575426144636328230644313521836280899634136373683693684498852880631865167611985051088429457901536416975618576860515482985471728391971430576060762374148163148383881110528332506807295348274187690028965747195200894358225039143971698001158771528225742286897725508625639805767466069155831245435831925866734157222694314417860033024928667877146413837261266325099640210889449607459555658899463580287583288973388955838536729986360702722681508942600676508539218273185013876389535173801265683879707164)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10348569440517158042177966022004428680310573573,8386833374748628307909502119905314501223664509293395855940,10348613022581611540951742236334772703173462597,2476146073244380346104312318633,10348569440515535399892072316955301904242723567,309512756606876441392728816,4100212171067032228443660897009,2416744297419179493093939497714,308302354759630884433480439,2436488465935303510184976665336,274453317362273776071035649,28272734691963531824546802136677706449791635530555482948269898107607337759,1203321535999703103329299030516326814501666,10142403245062212757591757280660259,661541779580873819628123206265825585452236881731701544,694494992030771045896954705338761978195543463908625222,84775480856703264373293377567421404217967610448716,3451274723114038162033953772862792956495264324191648718925887991728991,2535567187750786389109841251170,1393962746258237425413331278025568899451749,28042366006442390670183,20770821689094342715792078175751023,32765381086824289356667,3763624253295638646878329785212,2069019817732885200831449886360306573036430,51427829202152152268533309552754559941912942958955831822666725,343786037671437935576525935465658852658092345047413792019289697357397412858879]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 44686176295978867537873493090267258552997237835145020942706661884897627619964421304538105785853984286125281538947022060815283652058164867350419937002184263130425453102124315311606697171908069549841378294466811910767356946456638513081673399196754242897121484148694667374633233687653250336389073065962114036764604830284008421819528180047630643681584280414450151551560102497442452896418770740671037887773759700975278382582873798758001239229455134014820670410791337169503620286228709047503967082428057681270423869379988568249011938205027700922593912298900341480560594658407381532141467899144438950601314569863862822515617276492451495017052622660151027408498589314557647987137148506562906230893016225555851560032231511236678593108067819511734619216890952927375310383132826191187379930352848130032478607703564344557892710219812497595535288042755576184198805754465336231267000006432509004147900081975259933943963930271995286745079431607300673614795860001299126805199947758908410590984790320476820798446378272580590302232261083160279867652836170596867376876362118323585776793177999714909070206470208092178402615686848250109104056246363649940145935386666889063708156091405679563304732494695139246473773983715741113924796871967784053573966977173338193537421908187679112796179592996349336529784254225982137768741539068826819580334812387280282078709443380562258116413748400225020244688315857414945453464197002727657459111307652597058139624363102602281527192262505689207912213319517586248539395004086945472541511007954889321367647143540531827454950548476209559129646226952560814029659429541623809243539864704917205034964721290950983459630442048437160618467996507554300051172786433044411737760350269967025613557249492212035811205091616487028510196173746652621910528482774488749919422175227950318790196837653322018251477469883242116325055934333369474527618523300939954407051357774808812088098634888051338381586443826187358466213549987569358301318444703162902969562003093791921830218130316537110645138668092070922841725393248845315978901375957803663546086966197395508966786421465712737857742994721579195151586447937687523229643391928077217911345889315446250517666420254700421342009286119156920895215212509876523264893400883906407085333220980377181253036123877805271509969671629624438125141587844762626880444252809192411638022760420723894023145566431212742548979895400947863199242711209388367448967609202712793633945230540059801278782083636084364840183139625491928344845990944710684380835453117329037742281676109798482342072180677468465902304612150604850748338083306509638607527251873298604440595850020357529126340855872264745320969196921232000653890433476758030458721948196691861515679010224348120095098554846616951038989996788091846605816362728325766543319495218600774876030206400306593191320968713976734155655824395734318429914528598267763513357142680806696532)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [296219589925484938096462937,296214867559002059860266075,28189219284110676773981,2535500694469524257298837687427,30911303466232076759022496683543712,85080409288095339662013562504493026664,1263253105531681543188907570241737843821995,274448151949577203980586412,33501971603150743686573,46773628239746973849262611226632491982322576018872,3495186971437452730,1263253105531681543188907570224144315207156,10348569459791288499612904605836423006489169400,696981374021653698173076445776710159977978,83086567294417965409935994138600820221,83086567264683225212752695040406081022,227305210901750386651713023]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 43444880755395089446016362633074462967037686477204184574346989488776291985944509860311067820081335252155139732851053840155504654283164545311141863595079384620881414152340295235199982893819056931159248757012365959581962602681454502372546586926353054880814039748659808441275911717986621986678303683989919720138742540683036345588344608683727723743685247556956923391805258174654492116722045254450839298576366121964675350105327340216288661070577837405115658029949820117226736901885356477200402148027340334988918747442338899455421179061386286453252590125616667920606847869254942367676093500721063561830780621430011743430967331007676928898634370727156471082388474264643288481660809712612967594478427451249106272060468310002791629571051268108864279611137645667163759244460204222996816137039630089036026732488202889294497444959414879497247921154264704984813440049627109817414929037721335670409202209816946838317999338007643311538427907977369094102486375566600702561850370469045326345269732510443547818492044437285344615695635016308392789703996602768787051371696226343502551803651883007155635119878953026565240089131182256489286546494385504315788988570284951047373737286704304648556962173181497238572510035984061046827132374104458075273884647476065902267964973799357782178954359768600559350444309188235228671209180320362738000014032939428181284964894783539164455218864856098935319678587766037001287992560705417861181223450472789072933427791336176886447508161190239351726500129552906117207534473966875365804049240909364121116142254579414967800507569650112156086089340222359100711547837850824025780316559620675750439100902267333348447452876049258729330309936567272145153022683636977451278153338975978193781438644161740337544081146131292497105632208600768685235037658920673633315076582009010753170815263595715415384638626092390242641665538040787911401599688431240477682817928688794362592278835885136442037590591493551901683896828512910267679236615873505635404124876731879837210778024480796238954691073423109329930309851329953404639017153236636373409010595727829829275238433159526843083221580024924229081999250460725001963125415038464914739749876073263508971586231241905068258690769430161118223645095657001139824864393897718967060259572778144010162808625346100895005863232346936222786991483842455741794312760977803309917770830232995517277008227199671196676259645991473806333347789304563707032117959025662190595661349564447347103015957153630223747580010667839530761487391201393471057315195855036423060912854657768024522950103130767412201175241827169990988581652516419974371873871335987969793098426719069220875388553470219268281141701543352987278247561647720014206173216133832589107236285810569827016657282845127474619849826736669474601140702378299133140402214372407249960646302587711511292457591848078314177453030171158737042459433521114054905374706271377754340)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [154205701358847844627552193630877011483,3723878398533872666537954627118,3367343199425580946204849393247,274455235805546283109600864,302257726129804556725243489,993831348713937210406856306871123574883553318611078779,411052636774753270960901758,10348618467098265093701612352282243131797425845,5575845164728878472368030186558114099866554041,4215815705823989434,206039913505679740117301949739347791554,3060330444233711567628704894660,9817835181057098257368820416794309,27747505077725803496247985787162311,2792506679895150281,3733767402735228284338795859658,227291336896332418174045899,1197918891975525119661934657561216760565453,4143678938357747406,19797909810141526335235302479941327,27747534806420633621568619306340048,27747534806420633693637208460545745,68300335483667080388884253829968000705657047905480657463037656,21990698821033246215898,44798008113475841064479798159994806089959501572579116670668589,81487102172708734511116932659275077003682230718259,1214226522801997666187833938174829386420040,168830617460545622508347387316708200279,667542340998938846132400967429782646604149655780347808,16504239328545071168660889613711224405542784945,180147804597778173133737909,1862041966890584341755393363899,37487225101557207551933,20608790212578713525710629018816450,3050424500311774548855966289859,7577023162112542808118289205658694963800559618724939190223,3424222613727322429259607750057071816212723062300081842263209471266774,187004951255667402641447752013570879614655775564394364842300206839506174307575014798282750,3367377053923592946074851561471]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 99167201954971359788816080192842069371039506391794743658692351434373170227305915301399965572717272177303549366504282246233711267371264294756375461957449346627724525981659108476596435575398032751933314527884643880920246188580258959969383047662142576911177185255557112604731618632824413124313651301187091104615961919256562849802861587573804832055351361802097656599944319557045777043412275654710822702760299643038596677795799249970992939654957928261850945120874926292609214270518047147878957746353640159171436594474251583374406390292900289963133316946887759633554602719542633177718326298831717596434880154656622645878353210519210062743090634502149672509376309047862214726768248376341191435508203821919023514520977462041213605033306678861466935164862728861022378967868493236595492130807482059717909072160039184192835267169094348285308436832672408328439795292388335581458102328318856453908658962954757975205798765159256313988174581365410937085430344250443842146733931913414940891632767006912015338225489847495235947442061072967054695395687269522616543200095007080904219913234740271103971623644648172894186280760690912867491792894405909245898294882663564095117609047911302798649229440931954645312979283457703546070371037056973198078626060877915394888279909911872695914095945728595271140967113378319065747065194091536007174806836992495175747192343244063217368496359098842383279798655395158215664646079142194901593553578991083560345908053846735362305585601570127778501585087010412381276837555837573609918550112711011651201251353625230852924040591285311479980688740456805257334154906355876670451219583800013861964230535971278247532067770717788210419586042174966758999006659516913899174035981143362173377990207811817052240965673532169000738523155705658504325323569157455232708735040249476869588087827468665482477684686795323325244741714049130618261895871909768882929034458990405432769347085123614449049640319490345081621914792024746739423014656488929624576401596411678691990644139297682635576430977854991579668620942699897058886345739291877074355994222318212603124941723369764722723900006008831079757572064449779367029274993321683205066049827569898297082440169755358104933697165385708485000890039852341072481321993698552459757933673484359957914839364023666355004003812268498898797963060664054084971904749262934628869079477555627521988897691318875147061865709611640590020768490147284990716903800855109170419779784281911241165069776826618067339844758452887021064495744752704976818792606961401789559014797474569039071518681597382037492813301785358790143737384478541733723591790259626884459032908134216729378679516443076452778783140229453097865449606291204094056602234543707228893632152552472122646900144800090931316710880971570096279707291794529837749458632365096278564169673599071135119052719340010191034652749268118464076321950142964628702499174252560974477174619294589804383999765553537819426716505448690881280380130377718350547032)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2535530924108971113908731662404,9947156026941984193251578693759164667931807918,229723062540948864044323016,1881896164923634783576524738762,9947156026943525695995537477843553455801520483,422938867128475002721898185384739042994402631698598924889319330243,93912809657715861686631837104616131903725675106768,667542340998829941151774521737910590760104570718573025,688507216432526460497869808781519469156699322303959549,7552904341855247112079577211792722287153504422555644908031]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 23444340272688217831097905634176949299295880323238481677731170855197092236604567749169866532538740874959013884896521022419420379878469215911527019449702022939880664359962457924514225383167262570035355325270409827588457243597262765446432511320232415385567545322129196002397055593340825008542116883878897785367478814230246119130981332561927960939822025391296309669408512692542882502911353165339341962302214016737714515116662664644541692415949522093647531593412760391672617717841476402654210202520017816765453635554834132650980704886785436933240715861322648147606437614774895808754277026762282045299502367662704935526527000624579642881334752937683078789426906567074260563277654514471031919361743951757050738540960423708888475260298795358491245952480533869499182486220794756200879845551492535418114755976817358051021921836468268856392606917413055136314818435371632299407518339792667799355724905994663403265325196715381840962200307397982854552663761871744615792463359850495121167486711053838782607576663464912415632069603600927854074448897958754802762677372217300226952122528678194418612200295049416122780656750682192250446171062239483876679971564643435290585164088760404582620991849412883084150272882819768892656781104875936332540029284814287301639694487218250249406133969125504646808148476378998857289735748575866379338912597615154925559641088145162688289603175732033102554033984920419045525340842967037950517652099812217261238712685935893832371456635860749305789783671755196267924979168714025292496396417574994216070346109371500518411879095963039481037468819976284690663963819719329521417016228226414847647820928081065709635536582093263726439354190819532897824744839605344887645526070201769377112105025191616836083701019405552505166173052704382788684578185388149922478750562244110316008408454455604385229088750168746577991803922951745777580863615437458318339454885462744724778255096202729863203218037408993525665816421626532771825826957373606426940191219587681684239236338514720662461136281523896752966130835198147523612139813520064864720379671850342953360659767858035215542288522589741214665938306227127832499254261903941409543512756981400307354164814489580806529229707706751862886229121505506444299129031025823432124058528251206329695298528386539604853320373366645193639605026441176752636697893280269219930705229697360663663444760081386982909155745049738546802243244465945385049261111505903881090638034419574963850452231317755821449160430828877704859982055960158189567462120501306098503571012407273753629281458786901974780482053948042647511433591378091768089062297526003708660153640009756113605262958878976172672800902393249888847592804500117395256379686363493899296718326299801013532924826863079019635126643463962902956301659693876386580039941096384437130525795834592559544839628182028544815002031676)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [81487102172708733050753725798084788911142087742004,124959521157990993591191216607003431477,2297894797731898208273553445432,4278468282136083506145896518201,3387128480717757740765258502714,2436561007092903023125591249467,229723651251289825521586749,2436495720374529804071376507457,186106929581523758402573218820060303940,2476107382895786019169014338117,25962752021863400147132927416750662,28558900489821458297993273677763158,20609344894353075968859761967256151,5709671416650001142851156340055648820511167163,30830530399283615051713956195259069,667554400126926729636643841761702825982862460866974439,4017630907097404137,138853807133287487641635448879611543865617841836782,5468605645839783769197344057003609395031560378780125942554,302259497341694917129949979,667554400126926729636643841760490801002157057430705042,3367337155829680722555200918422,667554400126926729636643901187660414959574172723762092,5468605656072035009884315466681342957164818886889667744703,5468605645841345017382495767365062287882801027515390284742,83086648750887061778014614281056703432,5468605645841344952032328554255456696401790633466821137392,11151586866334354474797077515316951171405206527]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 92315763023053115673143710552250213667894877079658504008624055097554600993946284489345799166904159668029563008104616513644026422175072627652854524204847255195339494525653016044060469964819257892139535455335790997516975861649908793382511780913952363679928836294977559310903645411351271747077499340904926231495896981366851477555006397316646503483882365267933357496515218921620982378856404523888093057883335668037714136332866349536208053006725116617629987789687331405854288730367856110290282361970657366191175934721398202562696948401405563427978450549594747165245642371721062730978955018490081647275449397525408288769699396931256216149110391995333386663711413715668671978403953089421295434885158494838597570997177051142235347451606805044442684943916832891511664241447893903549601246510874170743364196299428761564980354236034279548126581627116151753531894834216910613397713473353190280935587665668090155770628137389031380725495098645573303171651114070439011757144384546644441630026162483120030643854405207491807182393014638749300253703320292560026237448325569222927981528529113729698741726812751294637552625319845392254327514761715944864699240985500676013888170613097536938326948965348393590476296309617493589367730432552987525974924675344611620084381763200846261990831149567896115757191151904123133117374293784500922377811959830840614905958619028833390268948724892618197165756982454963272389753535762798232364457986529277111781017030600400294646265348033470027755522985627527053461948763361288836407048179306891665478301613320423059505234168180832925920522566692179987374601582426747056134444798825994599623589309498712671163046093565221647409888704554077549631048890934675328104864373117285535069294888910687312390096572624231190163901540495438249915959723574465459041892676696397735318097843673320862577813848411804576616874296703602379857210439085056638560542261615490333036754542409341147988294094162862376543843373715431095537890211294687918390401470335943958035094963077002932842597056252969182068716790899574504752299812621308912271473134213905046777572224373635950704088720589542670087809660173929489142128213337151419958450721429521139576561380298352646519277435643793325210974662045245244119882971707964794456101605942622237471328362895788313475057594085907428365998660351746293712329188525004947307814873755840544829522130914124222023493559679096425915807783232175260407280155405829157899667914515716590598477956852790575133337922470853916464172068765529577361295373526027318866250890906185902700338652702867825100423041685727816735467891453584889690900179763071719511166965718032037939252780005440599015474724564076274764636918756850610957566337859999128807069310742419933055939237647873664572794403776096140499065916341025067340077847232349701303810908509175085119092398775736314116061613903311371159397061203137822656912327554188348916411375748225413755491978677010833025850971638500664346088709672)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [411056769439922923483354124,1125493649749356201945593975860051630584168472999777401,1023668397326262230381584594438649124672635,696981371668507914212095915235015677465770,163514841322064001615516551476487967915,143571552982982603535243055822977914028,143571552982982603535279117613399790766,37782823236932497724596,9411969098237933552444262029513910,3763488852275514107713965413560,11151712090245706077004927290017564422023566596,11151516072980040079194600802776546775074231557,811316249306900857429240871148999794283799,20284846123549676965353822151660824,3773381488715303467131091965209,166170538460184690109740616360715244826,166170538460188312164580705430179566876,1214274380121290468444647270663133949515261,2535598623363853164435616323071]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1356212019870985866724551822389566374132567479581776489883095224154952654202440533880240182385468985806525416075108534290262877689314086469974876982551604990477661423589555796156169270194364524691686308595086262764181982810512633758763132899112729875781772467987959605512676618908153019779634913593406677473558496743590510386175250530541689153212835020659592556283383148562109160881756039988248288754025030050635001012863808398395234467914730841301702110418513064643454662640683622863443423187627131154820103960566935662536104921216749589653684086265591929306694863823396557812504448214771601017694650544343038006194971245690873009200016056728883835855705140553606490395954666913841952419948634779672558929728209117354220855013730047518074832419468949147881891993390973858372192143009706937494060515065188989646165339239465137053218376253432375978221859995152361153439933332056586877383237324751861803572620598242927574011360556780026850386615891364183042217452939020289893791925813505379695638946560859943919331607281714747659443560901374551858077860360513401726199935044251604030999255660300305926215100050632891203433220004237503042585155211164246703979025057983991467948934590813135900768744442948488897347254825516924733148283220781793827153964821017630637830095292248500212363645278656533154156364043696513130799283842067148091070448833547111868300379679988268601744565046497737351793817837573574286527633080350558748977051304508585766989061905551031563680519106186306309091056669721712391124876230088905217863106894435198873866579714880823491885569029201443315843988310323497275512864938467717395094037655164445104757622902434423580927096050274294937346253419958334004589299515076616020864349851799984962442569574597561801935407193008292143304254516570430763816188962276353480599268786985056933568745724918415660776072068199132962098541595605378300895647240314940978707426555057367506194583894352690377536616110276142348882164998199154735224802703247538526106025664510796701117276989607981566640026551885632983592277698883612250364311390142427838026241493437283038183258022417424729595128014726126433564444867841567187633007402547618968484902145633473071871241487610511869560624093541437367409154947856245179355306605479179824044470182726774887344513410083210221347494328014422877059943875405356640538983089215464606052104411001828853352459524199751343717920432622518113630395771236419654945448955538888861316597402883711659240572918415372732941437470735735352250894599869192992589410779733718555632976954509125802226010387981671912462151731515127082789972443626464858923001049294927480063643065646454668600317278700483804883498640787698608229460457342092178537299040779801401652287089665565149316689130758386171628556455341486866450360369298712165711247242674805025316745363087451458324635303023505299111032003096475052820520830632838)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [898428533534938694949058846178911397402374,2436534409838815296192608753552,3723874771756071542481411692453,2436561002369383574763356313510,25962752021863400147130726514743208,30830500685095894653653886359230379,3367340786149004507199609919414,11151575962674265167141479227995404835572570082,220753629654550821943642649723043735578606234816284105361670375766978095634428,5068871514303715733990266754811966029129906413189673395228990925330431]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 38110947335841524598538955832643972369476247842221303809271824820402232921046283663538980569231563508509964313401462129591551598929401319402290826096075909715730442447711638503736503509781061043829715875616325965373752334542704973847836943681949040991177844430565695310203907729485443706904640482390866370091753275677062681097063555880117264414743953487405120274524509646826855839196179428189525104653249090065978267863836993882437074697761157115373397357051923253519561684935899647152266972530061536285258261330666584977904390889046980655221683973566154966200257023554448001229175994130150029776599935302964616712599731053073922214890348453197340199317683602250179401752630700631012638316585252310715434332738067597182643578840322583057594715949969848215295309422324787680883080600085493606194217257855685155118256714449044302710990845742381697124012673614731193922060868617817478758675881040399834882904232017987198582924830960228734343639229340502352751884020116820102988500036964810978565409554094352905975079940000290356890017456904074090742111047589966751990379110927660467676203760306471287903203550836383105618742890009182861712167816335195726750359409696149704277613358109051132942814705365630690802213441388141514755833753637886005959322091252210807671966516927110155542780641939318128090793798332262785019025022514212413048280954541220177191426434029532922200783976676155801315407347845633441439046587326593140795345918225144737302367499289196633183799959404325445397903681294362448668805801009828163221602329569280330726757501750478873260119028745500304422715755597936325564697674387971336107993270341703673680434220271703504567586608548576520992865754257977032489570178265939008674821792506771408208086060693803066862561276343881513485062430496912604565056369304031248433977810002167141279550920334296628034776182321515873832022799688565059374300692181456291643296265088864097708722055314665906613359008982374920192474792946722883066898025342795476846336502462408886294016708283364494997887344302846560098357581140238044830881257603774597544012648472912956365416278969592469809463567242559122948154613564124534714862529511107388373621815156729092628250592538596341085786070858987637965091721535323102868939252083923138366657575468109609121604440275019913195254208599803195925599267062884861278695963549863459786718799572867352331658626546723638087014580516231965027756493570650887129206045051532705551092566785024008114101108130667190063287140182227294841532679165727603313612920630561204873707767362221403717450764223217263533852030738046253972495983082721390055621791933117042481429502224167451190452460305637869276922586500697764792385057050424809179633016791268701639013974347841015140490158269925638473160955215637940471141937336153848862546918884724662176931838475916450532079971074166188241676668764416903172)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1203363408953596373620091671224082582362163,65044182918456942568879121681087782190493310310473,135411646656250855805179981,168831915772476186308621453178810947726,27586226269962689786492989234665616,37487999839433660848274,37487999839428292139156,6277766274340744426680323934445129640726906422510880741540,751362750018220619933407569500593779245483495813208367,22717259502745167768594296716548401,22717170371062339221214503979604274,22718745070691584386488228943386932,1208822549387217969751414830104867672709485,2476107382895605932360134908271,20284846084862132276231651339164021,16771505347385301468805607615698148137033324943,3801394362704550303,661556031853663327353148342963343730313645798175726016,661556031853663327353148313222558166144535790708251080,1393962748367944823681603060658188881910218,309512757039468307499997643,3367337155829680722567013489105,309521021180690184077531603,661556031853663327353148313222558166144529193638484461,309512165590569318420339182,3763488848733342895804341737969,81122975817482539250964805665317029964476180781563,10299136351087990572602006110305430890264057993316992473599]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 44874249884901247802161362125453292679718717487039814993007616014773393971341550766962125925660522749836810572361976853289627568758887364003137705059097084450450926990799632346287496459013201639840202342729594841502735386495768053645859127103873932937059505642685426997376902186435685451995946340980377735871472005269048253878722811670967251622970043730230564603034713847619249554675509485032871896984828642489786732537124606487770737535482855389393196481668848001643132265038071563825242204719855309213719154252566684459598370702759613242695141373039643650606750775338377451355601489927381709429021898430846637549855370290794389220410765867416833461201175897102693690175881835191397365685918246092674782321892833976128529914119821046533223486909681936130232161932928480983991824078356816810982160130855244224843988282897965174318016608724254523433318246027372984951543922080263761740175572056590500946518773065001607010430137198613026268835011815355888802539859457715104090110870473264864350867794729495744946556226031877755154875884496996298830416234103557763708910894809667739925952503581754735433316204572841084713780068517664993906203068635842662595915352785070095992366200286313079847733419184426810263107814337325160660651088299872253271607618745796723163980911382422539685855251600804007594063066663530997853547529980310091809202163985378574934977682370110309138423189670347149839739722417424509954494525537737767942083420979750890531949281244363396203744713632208651594432324359778064167128241159808058845515693035162981431307400439644343315167698263980680283540852622628228079461204994976364321596759822961925292021305865882005269343146945918246632069747579612722157832948893251497859896492452688122560947936806354311611885374408878594569590003877390472688103045626701762004500752172931539762477197083119367373578952784091236069722670855082465636574149065844481187940473223564322521711885457881528447171172961022929535030419697419533222342721916266071762452550526387755905778663804683229048116193932672622717288722434077009453363801079044284347212128242564319413814584317116511736877431644706239277886207576090450458047265952329152219945820691460708587131685044569381650879127906308040484078038450612204490040274321986224358601528615945776494721164642769882349946390288281061013624882441316288709431783124697935369672613230195061864522961153288704703014797285594678010705601882085428271215730992301165534381555772411205372905033455197968803059393465019545359347542579065409626821959263342644995203227050208673089613829733148855891464960097982027831039186247668511516924828105029437858365733099309881248378632450491010480140641731226493862809455471642391986921305125793037359005468154693002251066710522969735017106355501601736608762750531459703074130825010209791701367146234538340215505924847965158861141246270985143202478813528024695328)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3723878398533872659940615445015,27666078314353346804657633293392416,19797493857449670734956408679094819,459429740211411966121368131,1594617904185199455257750329931,3763492480380868275941022292556,27586166850049729907865421857053340,2535591376155047845165344512671,37767556197890505097470425466609504057624543082365293350017729,143573581461640755020434902707264576194,6866346360006567630420237916703240859034812263650397313736,2254115479218380344058934179859904699456361,85080734113695608074202036423965170539,1023668397326272129066195599046527317105517,680645161547690053823503300002206146255745,1251232484648248329686005137254827714186092818102934409,295005647204066358923516810,22717170354137377494408116400970635,85080734143412213646149192186953718668,268413411711419864377482126,2436561008569110857401629301648,85080571874225821260364224518276406194,2198842668740582103307725364148,1203363411793371432843489643625666720488380,10142403234181880543196274068446141,9857953046147861700681807567272016667615878108,383169561246465979624333250248405837043287921145830385,5419467013309291725988875885646301577575844416327628119039]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 120783025558947722223602202064238570494646532228917154076110538122215549237780317063188325132671485595247688849696835331659808400151678992542274339169306758090236461198048617554686961083224127575358452798303700116813151082731463181916228373753300843845351744828933904722256304467716057505381010540988295491899648675259033544568277026933349049446102076384916647048505713788864187768047148297292739030466845323207712263902278262900573440808601036976378366773056769035393740436352328665130638970298594703531248596082442862426892757092194329753518719615145029646364755750387478366780555914812250822304107044430759167637557707437053907700949499877369730044182572902343003092694562748265985234326483446228049465056823066480016190055009917805954833168525662805188866668866551526921001704025040194796975311595292707719880832657800308651617581152829484750509437784495242273368943287672468234320545519586998288969601606288101750118641834027452967555510801352220646448617727151803416540337650348526450316018563053954212498889632216280183077938037750230726252300498307031256668487393125716892583263125254008689824435674710334177692453846216321175833391368443706615989540909971223963830316750857137964688575120643342329606687627718580400424418533618175552417826961323640224790319695610309047791901299702810128066812656816518397385660273466949659964426064216149654526886505193730784971510831989292690542729188690998555286612552359820336975711200646338210392191793499416108069798434167306141277455766578311071580765694567586068179387692777279160979623894351085883403148735356690370732182240063380122915045144711613569083054426379765446758807781067215581202507707235745053601197208039516174026806170080783190492377750951578301847516185200280863476673707505573795983483202815978675196061270391162612698496576193310423819646952254154883190302533540157160855960469541178840082587529315176892928529599967306575078415350059154487239033232239724484960391809747576290830887610723268884355240455359847806061183000269532881626120901634715560454290693899085105753536051166304333449580850627799918137743736052688674600270879118343267683654549176263137670310204213037275395777179638771146625205754280563908887069563582164235370655876268933362849228392942949473499447010720775556619111938384650670375046738538878204377621485062651363407539660364573944187117714541243862444694412647496411222198020719194363341266354816558794206143620701203047025064754611794675225107565793790592025623094241818439639919611212453870657283110412521215940411440105425863059319186893823896068462398546676188479931171283998483431298569342788640320655549078304607748134469258438046511614161883534455359946788401649824707220805438813576919090259545364952035826887639046993862645598603193560200153855866043919291416623812872350351575003720424362969500202174885651354692860612819523003338763564785382262209871804140249010854012480213907760573)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [89161948653527241843743446564450559368064307715080,33588908374264018509803750270065677,2068999877528046864369257361146330142891031,146894947382030807326671346584971041953,1339504275757766753498354315950202782637225,2416686261009114962061232463019,2535567196015630295673858186416,37488234042038050118833,3723878398533872664338930392243,17858051731750469164216,116066324010511268015692985,14273266467229236316095108968782006500115373249,2198842668593530680430647598276,77102607424233405043530158573735271621,3119756401822760345730691194054,2535567191292543236859000282318,3109815400527848093798171073743,618771989268334847270774545426947543012049803973129291789610147033,8337434315417625508461904529845642050266068721183128181980,1197918891975525119654703263668344974105821,170158709324451062379693569562927520996,91354736387314013056955009855721626715841270406376,2535609513435678252242151759083,37781093810703712935148,631635857564660128097971184018697040616686,413466503827186209398775025,1125495108976186846192418974575457560622158063661276403,4610661042741254166782012891628135324547568433510076493678295197736184,17525586564783575389440736481795325,261157199273657172350491905,297427631166020182354910466,2515789173149879217910237519107,23041728526713207425733950033255684,1198469832893439347130444307727,2535562346143667053300809358611,10884070420932659235538204250441088794236837148,302264220284761692970016031,3169281252668854065075506699553,372361697398332771928038698,2179001770810963784704763780395,297422907826676220648250668,10223443762676832205735637024922927,3050428136091370625695795010864,15700900775204962566856816045661357138223324466,411049094909814719541861685,15165508590763737024715908642845736852534353218,9220139762641211766881787293537816681693916037442593119571,658865096222756303902982649870326611205460,164426604124689724598934870,2198811229291097038572196093271,170160656435744005803446789166794595673,24015403004544226422823440701742426,25151049593384300097446884882046299,631628548027845799785976246170498867289439,85077650652576841964038427477195677026,15166020388071982312211377923124826670839258470,10385792160307066378863977521896809,3723869935315049428403235839338,21990050276291109510512,7847215342622820054804520783701611108261399958786474138997,10884021465473444963238245604557843189440863613,222468621566915249094483333,302259201581102276361805190,59179425048991498460552,166171349855642718747077261668211645835,1393940146785556508817078775978911127592339,8385891510895117360799305494856770112494820756,11775817133221495082861812209843047906287082901,17710423707376619380118,17858051731752616779159,227304325205736502773570968,1881896155478469401901041343897,145085266750359563798863264,261148048643691121528823201,302259201400945096052858274,297431761831569602573524387,8742915796192487662952102510132936144842055076,261155132805984146063383973,309517478973484664760229286,227305210901609636278066599,413467832118864712154013096,413470488504063318486113705,194655505881982355378167210,297422907394423020229254571,10348776358116516409148659358100091472247545260,454574999820961199659212205,418302649899564488285150638,227304324845382561886461359,215201488548504149936594352,2416686261895711759638232751537,2545458626037546579953897397682,3367343201196612492469042044339,3763492480381408751883483241908,3050507925786769816690507931061,2773090875319447709643302395318,1267801731895307613629821115831,3050424500902070359214671945144,3169277630613869768457377865145,2545513024601853588280410824122,3486193907448908468233561759163,3367343200311222857509907357116,2198842660623564359710756724157,3763492480380958365525486788030,14929438211689261667955103122578879,3387150241382492778688722820544,459426788732322787318717889,3763488852275243858746142023106,8386082084973357633278787767198352864682728899,25070326071842998660240619355135428,10385811996361914633713874610314693,30911660032858976517959488876731846,20771663582630405488743481802120647,22718131052432099414376613625421256,9655338201605126082661581664705993,10385811996363685593209149619592650,10385831800984691560569015720631755,85080734143412217483360249268320099788,18466307500076293958853520977011366660231814605,85080733846253407496521657868344122830,170161468306592782294672906401535385039,1862195270825495546350219243680998410116560,8337443291960682054779260546855089463997822114739210051025,37782318835974060826070,14168720933606359195096,411048357040051771159666140,105189091083351336613109241,862025169788410,870821262810619,4001150368161573020885450841596,60212442717119233351165,4238854200878951337349124546046,114094956031]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 4777208529701907579517638826531715468712648753484513058382474183389869693836542355156711936987191767474522716054979218085860398909830229315673540243214056208103863647434353768688911840359341877524467550173285811287965196453678312242717473485274892282327197562525900712308108891166015068697026809601052083605874674520947095984500362460193060362403598867986159967220679419043078773322740856388848580816929010117694236809699287707221526178383253379311054045617982598188787000785231861211198846560328252230534726994472435153856908113105778189325746002859446957434213245921728326217013584306017960111452081666307744920776126059833942572419806865850915039257676842395599939914744425581045519356879214644456038667649368819381403086727291811875998525418569695292982157218601467535472329134623582315335212681598794122518213399291441136117980801140335318467605393031206481753023672158439622182759014805122351876753119346645925557677102712815202882838520393126897183917472207580063019251219564816179655422962387952704555326016018842607885419174506624895169235191799392286654066208199106146124834322670272943524925390965072470565929061573141909592594640879418096148326056700721624911177761676965910878062732976976251866528635386433952417476383091800389134605406572357503598757364948400452919971099044933450459778254711429101672298016770894541103623484661030659916122154734319627146996594236531353912601448110622372006625568013058625236729777363640141904358018358203310621355171184243066737192193395219777956625165862277878648323682132703460811369722125367858479704699133697338497975533580884779458054305970490369278948728769319004629397141946414582655238470245191871652298995128676582948982301670248446379156938721654966082093105129507164809672049014847908739692884565277234427995951734159905212151485271170116376599450889449954815798488808724373409004654971430436391822382321886673344963303765715497785723943787360444462870606942833978079234717716384570279355591567623092496816926005633666787525569462318219351504399951125165957391787010365396155413454939259668931658094879798797614124332700227825760234346119749664390111535428739801767344864948993305508351858889703492596343441152931304729055692630194517240446652962201514082473920640412851994374655753883855083760223978165218866272382224377827467988829132889864834402924535883825804391250643859814889529328512062703729948160133446683601258876839927055259216002609112930775797168982134300940224689665468038628456855197861011678999480138622973905311119114669232157652159703551873632212033496112629479973585074364676932070237241925587970345660966396434288087590240199792852300151174848378899406679136901294795140949290746516683964358823529988143579929771324783053015090949742918318061955573091107034430948540679177673269071037936630194579699371793543133155141945015211749327447260427145462329830751069557352168714603180546409668732545933682745280067605566862797021877026766230395372613546407553565640137276403084862267754883916233773048800448950026677237986408507074480364188994657884764073722094862826835974443919567680751352048643760597742810655607067852829331350252755720832336555412418973951093832108801152328034828354166172285879170583468509656611723087061203472252862029972274817067986755533337709782329702884638304013329511891084417042701128170007240885832309717900237812868415505707954168013)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [114095873536,112484802049,105503972866,881816379088388,193446579557942577705803269,227299306358159817160941063,37633087481757577338377,379616137759744881664646666,372361697308260779380497932,374779844185476006260039182,413466946621105970512453135,1267801729386442289227089206801,3367348036014483301639907859987,17850382528234634101379133168573972,137389539669944682074895056538759792157183257140759,33588938105377438162141992201117209,5709671415985549394324752714514569185215536669,9220421154325229633909084579750112617091863441476042776097,83750451303830476575776355131068669475,1242249362158348048608959474577486062730125435913002533,170826163325082162648871030433069555244,3377206820907235230660681817645,265994379336573462562364974,252563705030902358955804417944690941489,85080734083975371739776791541396954676,85080734083962077393206283680437263925,4522141853204438583,297422020923785603202145850,51427314283657363462550760480092652343492242196736672673848895,5787406638960162281140819597242692320195260292218188389961,1238045228376859986989585718862,22717170354138705659981423488687772,6277664515828814077336159877361088225081688978709654953647,10080960508104325051444245606491837835200880311,3367348036162057254217773276966,562767652923523849558572859310120144136239737916415819,8385891510896740102138542133583194031461424972,680641835313258406500188742717112784445275,27585225980556744479268970288832361,2281338068571817725767095456774943398322026,68697223257266094916808071260764743689634375819232,4610192612748615329439010875218697050428067260612989444090,2069015828507157388620333057618689423761405,56498112967870173166957133365361401855]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 7712487435615568641062912843885371010727713967005043453919796107630774376877845210706056957243153704478093191046058765300456874773580658601759585976721322767949195216590496251949432154068373566944740998755903553970462442857211857114662645973491785500583216934929915460797042485652196020588468143984438939257499418526539839673120933393489766530344690551944225328817528686407769687613402642781891691050620467638225292960126932350435147658957305197150108062197616583855830177089568284636642875133318933926250735550623343574484437665649563168232448408200602482321111691650850400923648943803388709757229713095961394494031941275314604138091603525494856091279424498026537612582298494904237709301536054653536708510203601536144418067656005950659174939976943592498219574353104269269407757590659277622475350500466547601147302166293814311368712749643192199430885725096065871740323014062487045441739491906100041867505913774166063554667553594488211339922393422578237355949666770133813216584374045052228654149891117191752315123000773075063997023664118076972976798123067281532730775075664242895524227833081229395957512057099799857181603637139751797201467273643460555161336993861337003531690848785850282497301894228797138027444098284272611519366502284288300963415963051230615761105693755671731844106151308959529628731067787582843520716564442116074378260666995255887661437287989310509482708005348884028869972828826748675692428110948248796797414589270906336327998950800144053879032417205565693090670784385927190325982336305159056093649328783555178594013648198203862048246806260161487779125378627836667929443426659995560452762857884724351883023201276482235906141511789988250550564764567337567795826762600798664309679912142823684403767836997296120478113195810206176745586349761201670890053579695236841798253236856291855698691795230794896069564333032413702661923878974694139241753506975494071031031003894649747748228693177258539508153766393506454477003493231397263033433015818957500729553065164613801785612776082642366228269407643696588638915239680727823540283124746939840292017577995197996174997656539103017783463325151156348292442882253549741477021196812103586223308272675726595860375287459890927642159253875535247396683230998028985878769194782885624228707700342941977152817035824897485321706540845722275815323466387300069211892719691536866920786894636615960065834159068902249006119256539708414990526683891652168611505993898926428281539115421683391832209967930818108609334626657940365327017258871120411086760859987139380043302352762756281919461058912776512495570481854280159935343364630726954398678805341746188038566548736508302465852414454833809606266863334561732342438194789669300853147756109980890362405772687904574981200664801002883762306152562287973764590891331013709011013077076402879195602061364208920051006186629651551542805915297789701734791710968641753047162931410770215514747977664723806108593332824380421037562780693381047945625276994714844512034626526)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [54446511721391363435292291009484103269044611637282,981848502945294473942712152441031682469870866385887336,1238057318077922088644640563310,3367348039703832116382893662341,309384789062814349690360771221145926148569235845411319261468188831,1238086332297592839738391060663,981795882552133048669684332457800027950159471110316286,124959521157966813156337533766015049995,6277664503039604287685347914927434601473100870216127013150,766316469217542437894217314912782217987106621057589542,2535528505667036074293287674151,2535596196067048590888668553514,6277664503039604293129865785662450016887094589124418396494,170156437417200722855854542080769155411,1709662362672979074566373262137031475618168,59768045339948243280277,284083832144368522306586779488460398511988863963485591825426921762669369909659,68697223279047491092369988466121484794711342244299,3367377053923592946074851566028,851196242134423619214658951139498382960529288472249440902836199773497757049405567536693945953561921479167]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 7342341122978127058782840803460352760627312726800528916688501354622342431101750220927030602578602581773930215659016573567744462860400790133761874660853278147477541313974860301232228183113891365357696200372347539829448029579324790994642303102242147259786143824293830502104181653029971167264924060189186814734914010193170460695386027769039021086681902692974107842662138697593615125966427905953376869905061424172669736629462764473801345584055894776244642926645993181572699806324155667230840588315829808737362557389159395292067818645171329051727977305641488641396578828397581329008737395289639449668176172083438488804323526442775916515422823410003702523493576432419874332728836707653936555821501968491229540984485447245489619728114912431627986291189467464971830930708835338652908223260851256678561771793824154961396755891791589768632610276233441007391891693217232372515091830770891624612277981441348093793947588550679753076427189644623133822250989175244066436127746732059761159091434904681494263509415429366938917364466647701281694922311189066941857045328865517575009692087940368415775622853256474848502811041811653971056616963294411917065590968246443696991616246595459253556555954851510391254620822754777223707178206249963839378158096416200306318167257369848415896304299775356006815293277484800257413129447203200345904460015338806167961974833992128488001136197900953563282397091728091676066360918482799156574504031255234792532374511481825052992519192392187881567884058862701466522396920023288629858997756116664407252977463807703837385377865655494529082559694449203151247173636298858141904476001793434014637854999706340761179213985039305832604269570476245875094505519532500095286240482551079144119453098066378048835473353246690957703654269468314284970401371660704265211138081028525442648330517971912185677531813086498434667611999754745326881701068921683640916925986254703957747169536502070772023665363122242287363144670243457477809320094532398996637116966217070144102068883141241087217722714781528018106664677230485314286488515485292188681299893076984580028658925500160258975315846356554500266432399374230368914110279296048933969016492147277182958663432950131304700885402461908110837928866723703034530629483414435491439727244253872266407194559270156941031922742010025396779870625520252812192380774725268880967234136087712575050122292601020568020673134983332240775027325305667283603238410337701980122300510638366298076614839082792817156060451382172162546675514705710749730802813507329283271941563829889001294049845727278450966500552872097221108995038994090348197838057715153519139331751258397541763291350690082100290476203044773773292585297840757316713567174098265337727517841125090631393089374472674058279982370845441852495801195235482978870388628717428564961661739591901323913815802134833141968)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [309516887957052179474571843,152338822082457663496020549,22717170354137377278219939782124103,29932286427620342876022595041064310404305849376796421846393416,2535528502123531816688930153033,3733807305552065507444992336475,10080960498133167932103210854836099325313344093,1285056438107567953941189736894376162517669,309502720497221039396020904,2535528496221222244641817256634,1393923531435718142133359434962039710442268,170156437417205553246416655376153240349,15253610082887369332504559220974369,37766967602859522995408954335790465712360270408985501036733268,3050464405194124644476000068439,5397422868255521418805795446584938993048773546,13738282688757088094964379444949793549161489324,124959521157966814484539162260548281293,22717170333581948959927705419801550,116070899361494499922043855,1203363408953596373621124688892210317288405,4597092193683414553532197787469655649011044406503467084758396754125784,993831349472162552474134044894261486199061375263335387,51627494864432812109248230325015941392223665670307832123909117,284130332990419110048719870,2069063022835748248091189430575932213453823]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 3420713130676166134957933043911823323241421131573807615402837191013748620944859519340644196465085857841607616935078488366749482566942125078642284511187681764365922045787108486100674384095741726300132308297929405892844856642870077059210860095235139331610038692181559410581492728555130707467719785017454354236812479019774782103342137857679972529448304753241861103443038746162689192073282814581928705297659130096490062977365856597028990092119833910234126132409020978945614096436174166009625714032175664445116683691175410369529006862559630648296577875152307371566658321004834935147486187662560812899141100475759012793042812050032093950992431115880910954169759494237532722627357722426405007131238403186655169262774270878006516508071310388147403203089642818085288372260838222223312966501965167660752678785857716485110500437542780879478110452476894313853126638205493013803758009842523758965383160717691333061888854199720072258467475810643857075026015996200878686389268758830665755508565649119070714372123945506224051869225887084800720334177472250552778526808715680556417695772626635941649142998530659340830840089749298060727890569137498007245798622146332557890782640358357006299224109915837382831090854129111652564663626260716036416310782471062644859030193169426393217085097963535401576610717101237335509170216205229271506291217406154918049561317974772757079085193245321658518695822400906085754827629055333498751242720210565550384495955831125399439171505389947116618035900227804737317648012591393766816900280253802237008384692400309981096848948221748464540030318834494177236840346610049912771838514513675937369176943521550236201172850300677368682045671284774515176069220937038531039489450154970237915751979573821611612310604967344910825803051716170156815015414593037423056956134008258236217502722931807153345457807765485596396153688792668887260249130307861807203803396533987794777372454724607419998498871539861629146151307373548433016042214148503503663017504114404325971917280168048171074320495692232299689458481202619936022857510148809429539928597024295617567599749522392225807637952765333396765097633320735684448619303387206196762038269521664612398183792420179088273453388190780135032421245376595427529485851915917920517189375313094925454632740373752811519711233524183201476449356098014139084706552293886129036091968899517643803434120031561597713771411807477259674638520029293901416195966163428633037222375154624464251982256128488216149282344488806768024556851923600512137006800921448602965571712332143807985147333532084101729351578298455378256784598956747950039488343308955939970084223124652625098138961778303005163313921548917792960642177586685515284313578931996290698744487494467479953474273243815571785008840345511866483763599231935789177065575067004380952764706182516327020259280089187526132306865097139905177004030171964185533671674903579645701119557251163649245821588777101720139912922970549196290809469635102029)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [10348569440515535409795592630805980945679410233,8385891510896821281310274347335062406520661051,682922157986193132752606546870332065449460298053841629806454662273,6277838095453804608696629464348828758926182320205472621735,2436488465935591564637657326766,5174273840196140836217253845094856379652007199,631625224633317973170460694487459376162151,124959521157966813156337533764672873913,124959521157966813156337533762525390335]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 44066787191319924244933115376960088024245154496215615894229332629771817238924030042368175624877745011742930014804089555431389559802955573426127049380821849046564765160287973449807175212815178297290137516858292418879185495232162400864389689332453541353023479279512519440004834579897827325398526769536729815228214868279746179394128535731818864318856550464009907236254213862106546753738880289573026751376824770509162569120139478251952107223883981911999636421496110976448330572102156042279915121257587223346317079779242475502634554161320806125324010628462507625079102350173215695120032183404847823158680602118003495258032783739022581327238716062537784925334894027621172507358451476878351426194606640048229865606200311550657313773299134594333862000754854792632784102258199450874599256258115037030646932950432563977879899912608401118680033023712703850060947779709597113240709021936897627716562468133095772741160616713181110979597877952318277685441753418979510797993947965188694113736280099505964916942063233426109083156474387171488632102470206332004969316039678867505768415488199825243522204218843867148888420342879273521456672418075612453524096694249114711055994083389681351560143875222964958942541847564631347542919545082544431308055784892816685533783398766553602355746890800114051559278997615194266150124827448683470769965414740796559494015031574493641238540220572231922920081181705435888559353774582224606428223011070365708737959773638545231952586386606236695867162288498538494323281797168963764816150887543818316575388526261568052634858932164944195138549468906257832672729399912588897416070672831962946164018003540852771555820277783098724305527375848282640526437725847464560678751987180674982417146076007105232642109764855875878248560977828341631996028205008116973870993549425457048018089450590895801936528659754611494595070755705378654333335578946000064701740758964133330149829079565379953973714801030456533723810773331405164214343176474786537236470182275990919397094343902778907147394729863672413531595184064052702201544804681442048330160612234234618681801116347992514158885491958564685463660181695240789550336236162700461959360865812753419942422994047903647496406462132368441041894245519361665208558799058861600270731061871763364100935105691562343938734769339827739356055985693590447245176123286148562827480048494638970893238515026985230925922962275904039793704143485428012228860035788475036786918717286423295155055655751512505531821503644305517018912624878343136218481488322491257297113265316254920787489087535288203176457534620602647264255888663834155375020021200990664294034645734814375871482102657789178328631804635946681076554761653095102169240811747537298858024975910660846362141509124786707994251615533266777777854563112520024407888859181387428978774208633907958215808600806773589145)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [15253847797603370746623234101667329,163514516902550386756742648168316200456,309517478252853749068031522,265981390919109371695752842,220660610212471451839665719424819586706,3367337155829698736965522941588,51426627608900438324718370783537164012934492330489639361898183,83084214534903943587288441115556603669,1023668397326262219499776478398682779543363,2074460346621519003766666951407186702133068,1023668397326064137003494535455084490713040,21252198551937204512722,9220510915366516899806792607923583680158111584531463694296,562767653057355557962565615509141734662133875790505950,15542744492980103004877297052484368675319747123467066416412401387209204825878126585855]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1104469851622163725237316310257986443113061561423345443455955873847020704137127584632742242797926966377033921675511002302583301391273064943414125022922301010714884164420199238082463055707880266521777239475897181499179790226403911763317709250384427103515384320867637695308600545769421653090808689738359366406196826814584684391130364655831433203046058321444563715150891636157030060917652818839443354302492226890323895629402009435016997937881449118275821302045283205553964401524239329405455370856531022180385094770431291434911767145142855329582862446157569940348400445823373889106209534788983567167301749166949627539647755176267129380708504459863416089157389586416658829601381150593307583298372960889296895905898006514250034005144925371980248516080619093365451632288487445653092522861168387711076010902068429631898605485773922451087478907586083307831769767251321998262179862512620754117898059377113669414954470008753305923713487914083608685986045693982106168642700907798300501325503254760745193510821336422522280666742845676929030786801249641453931940615415469681182327556349124371569754163579125961355623641926824141356313809927788069626126502553980730027537477132442105270016318386177282315406194927236102356495562853563571961609852583173849729831051891704858000167860145819397869202024411720205483404463436143185564109787053410783804394362373805541549775007857029604737331391690614346353690702618627138281986291637517314414439780483664254607101256761099039034884393367875526877229836905048562289608340843371393998943737629436219529121328030394925478770209300191310365709640126993521305359439321097783903440972835860501931649429377712930071428415147335064267678628028159783393359564403537244395197497141768591854790781568045912784729136446841885508896268975609129015578443380887474964358860511661801635514324018124147722883357446575239839785870243934452913422949775746074718595589840608841457889471945712690645747893532974843208221991056182835332172461784238762214170455617226626541160811158000039932447191147400676974453435949501841260948501574664845269469733764923556696603467710245240292734595707570094538005748932206689310897443664849037122160578051259579185994511790744187023214891462815476333871715003765691601705027363388248944244167913045981365745454911905269160620913377778869335194830593131140489939519832375680750098321842142842342926028897433177583386346270498354449539813269916975884736522404202457640066610330661023298212122728080706408502673705692577462812124240834922762960963442099471433054117921117002377250674291615716051310128753978845941406314272080295550996204631598019058596827381112400161821809408911771589968079471848784763499165856896590648458145884470535010588084213369140428515414048923246925610755868628978941139566969327775677689726280192596378521300012745533562078328700790212110454504)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [170159196419199045224942597519960860706,86238499331310311746266889082480129182335929051199,124959521157966813599059391531554629825,152338674418424285179177154,17710603882151261399311,1551831159925417528819636474137206391236889,2535567196015630295672784578844,488424627460182234396616989,2535562352047057548636681300304,365207340926676709964329107287148805263790220012841319,124959521157966814484503107069613107675,8385891512890987744005569353586507462635842019,124959521157966812860973438208872737255,8385891510896740102136122510894375521227827711]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 868656473231907872914932606125500411373269008010461945524255264906969770014831777378697176736739601797897752475741868252671499198783943882483817827536293531276472509339450522564463973665950721341929909088821181241974108082806034578222480710816290143397648935898282372754778323829259899492691861642414717637454624521668666336847640261677110797274398004538936318368253054880486100978778803972487269409528214988107987305675896406560135624032885616566212648900154988636741778874921355396735035731050375142514408321834410083029493453622034483064816630413141287822348980993429374799013262451608667530074189288930391554574550963786522407827284081397327285034439009366551067170683754969883773948681654848557012348766498109264843587930830299252917554276679336000316937379000528962959281765120645896418564658689334448897168413476391077688441350486895059295051629550717108080250682821098828466927660205289892093040715193957119902707799388682751240955420119238319881727320387860776478158275716778879915022554752982015901555791813665062218309623598037586287742342176935855074367626450714395518239475271753048573396931972466876109973368428282820906308491478128425755187887346046022711716932016649234400492342387008850150399114931922713673152180025568338973081840131346500268472927714020142892228485682403237531391142749490295012087635099012730958361380195978345754680161045184546055302422831619072385323651025439283693870000477670391939915497623421050501322129332494563029982992604927234062541087011608159652992149350427747220832740073107750221308711664183234047705537741072416029185594652544425614281013729167411588209973575163978321462083537146172236848155186060355864624578197770104818700460540103454041627250442589293757290865671119643649626856795945364141167739943630752065613551394566739673028466317916084106585203044709262955603265280754904761541321615275696205774968876136899538269887140845991934439912403816781925711461746471435398111151285515004745217587411818001310726825118071815862163783228951237353329919916253573504350702591135691644970151505451191735835144360486068143171533552171519563876726888854699386113611892390184684088671700021141743890933400825552012726944015787872804919472039929105669293984804318251592968175791713006028250400808152470957142785335340684056896167153405919489755058206012399736716644883359794227205768127932254807276282929229297701938343039435378541386223730801523370191647361892801256015724569157348725093133656791027715248711473166078688514901790724008463732901413707339451817602483240700982070781815833627077959929595018899662295385302745267850010116978381498314746036101588077029234223550216686465945437791898461769177441308612732670194965523136556194928357349845544148427774545371266863008142011657803401870180011453391589325534042668575821196014818793476)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [162184639800244037890757020343890012717,15253847797603370710568043166493310,297427630301329053899778688,706469804581160966937023610420703873051180058101082755,680629208377663285281726134056453720042141,374776154674522877107858079,646567233581773925708347579990043526374604098620779169,102316533770800472852086703064675148936303837080227,85080733846266708632088552369308723877,13738653001053112744874765118280652000743549610,20771326787973775263238177400580780,4248750463800835442899757460147,1023678368483391470100947164686649667283637,37766697892625258249636601360918194112978800120244698971302585,138849792465543803962407896612392532870924675738299,2535562352047057557431700581052,1242253014351389233236840495409823566906149702109817543,6866349349145646301545123209886286068762905640046464658128,1328616562996617000476367020081393366362918,16949590042542333214455519863985714885643496333,227296503047535763047476131,8385891510896740102150631391761281937790790648,25439896415556869656262301759371961186907350811101901137394157589434081201507829181439]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 612961138366477414203305600147058081211361308438191602905189760663002072670481402552137841952374727353166489676786582012638440503201360415966286275534977203981745685999660958791339536682682867094697087134640169308635414064042579604471581178873352087987142096624694334736705172944472194510769163372815317988465466269878449183935727376006283837269958968472409891586500041595076436377794898906043946064614446046473450386062394514201256068036533811260961955709447897196543691917375747308652307982830763136710384386724695621102821205390954654444470832814722644696436968806700707539409651179939775445613911278788926119384259594332638885536226118861770163992285462860915633187625130651718425464660080186912211222846698138710647635515650433328449182355553035421278469138459097617632681531281879596698567882057639322123184587543696157831369181761339249313425315102109611562604093027795088187757591975148533711300923866363388070515164646632439787902135731959777096661079368982968582762803477646712454631200057737880553561948667910766390556912632927761611888901622886075720539024116844631514495424416840492423948168631241427760162246993783005773669228468836961211568494069892824635486166710884828007840391255757439659525367315064696081777683407973800485034053573824113277688568812031461048100464083811132488443248848036088114874854180688321471484360814829751374545656536664045386216052506147739323161071819062562278845006934670853931756075920275651792973524248909638798901655093006628614093066880683477096089471905711915615495265074725871942316334834412057166769954103129598241152315915430591478579428099346365149492983648106648766392533531338988769007838706886196339121762556923807344937451701672281315321432199900974501236325791545200662856222662140181123301565775285025573076565188958213299212654126997039874305347340271648371131220974447635066794066884850148850868570508280037259791746444189259241733639392859444103929709849673320623235918803436273660061275621934878377359933061335542401920558057124003608347493960356632346635981245510960276818538814731054213798623047525806258337423563612732871154624219779043238476961217092078447927308897102854674057881559199036142119717319718412233911454417603231955547557020037453232734192525840364384401178931326325186807598059328740344889718727174291210469552101247519516857765592445449608384829237544557000543684787065450440491047057772700770318998717302453393518214709597563037872662153687201772065301711883655330174125210078969284961512043739916047997214389065500693975324010734619027413487300094575348535548649251175150778229397073372038556213891525167904266619121714324580982171957261153322439524092314657155905000685024603777243530713574864782594201619043946635486965168924234007922547515342833976629389282324901963812021930203050510063708237601327022776097874841951926801205143764307277871687580)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [116066324010511269089307756,5174295620926242056840973401570233812857285753,631625224552188303323635254974906223979944,124959521157990993591191207810909924854,2139382847946622168531512356343,68697223257266094916817974781079008715236036210175]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1708283706615237092922390659078492957331026758486584818651229124874666938777053623055699956788796133844481585997816118889746687225447634291630548670099912648883788424109371158497402440826248896492628023454207171992133109216309928832812594830437386364701740761028848274115881839688819852423809400538793053970228289994096857280026312498803170810967357671303934031742735159224114530915085298209656295301049676294779734773447451078495232321326190491590125417843494203270554968715439463371909365036488403130785553968122026842302989890357491129915087626556746624575858797270673701279476154394589361391824625489729686761686228790559364095930388616338951014726432653475901718520225395885783712098106797706446132736411356189191403183115294710029169335344753411078792566986440620399494632073079880524236998279124059250431162428217623471474939425362187421317223981331534142686438819650391927184846465222695006340889483554799852146792556046365467849964026741259447279536566626955104260133856068070819883401397417444317715970237031547125558892520212278150047052141934323194966546513805325454428788886036827924312997153959596973051023109038973146856741783636805268524386302190087326349226194440055956973895944738498759577328825056502365602148788384086535112021695753408739453509624171508281392927706977755500377213589461503790129500677622506224390760940799464044289177292454412235919584544833770909367732778928035081224578414305156086825886332017790418691861986142915654490160472201489849350985866004912540644500459917410196806177446804961462973882335517775143523496089331910269845562757104412596360890638830008185991356926471374631606535440602299921962168403035807612242363763553880513294970236602300038508579752727709096372905749409195146936850075897215097306361739862567733555296525388486893645889839133255089922135800036633296466358129540505229574990310650455281042368407501182479626502265051571510309540526346640306783650176742439308569918338728427518096286723387156086845735570269944416247915446589450724567666363297423727071042434462428996996125242461533212123471099803557759292406450542153421058662881536279213479934351604544607440685092450329551228664543264443922469836173814684234470148747564915776123274113113933226154540106407305321427264860355152946839551419582173046052383221405965000531418631524846264852913411615331880210496767621037138303745551007407329933635124559912556482730098713734538399746403644241235108720197118723470097797104029804222697042390483678800409871447501643882967991531181283136515797729228363737540140008860926435058387800219957401182051863997311617265726627545753689578882632799884337001425658996635984187624078479883480345079440117239736606563146813413540953694558714998031397126784887522957545573504940329946261901902933990090430092427277864859596147072272310470774721855237000765)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [10142165548485412056689445037567622,15253847797606322459862207984758607,2416739456402662280596586393424,4610192613845856611033991520611955194665862005525755391842,4610192613845856611033991601741593609272435608324754009973,68697223273602971599012480897232932584116024962969,562767653057355543339110243510132774114960827516612520,1399366052300056928576028462816891151773663,116070899361494499921817568,1524528814457789228832626393986128329469922,2179025949326311121231114694628,6302184431694350566449611315776009564168733245655093276655,15253610070798111136362665520033776,117305104954960189886170545831843129930733481041500585908433090710143304525124124444834811279970037759]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1809986339539330721017459722554108485243412853018279709544024842570600043558657103535378955175621419785521783504233052308509177748049385653274035732570833265628601074381630610608459710411404760320459990393518997896497358721769228192539246172906450520982676541600639043695652807077790619945766395503942090322437072064773719049299414927044000910648467763350643858230749477405321191482969418788473536765325553368986254579098329806829439137202558088967420328215162933357668708016531868619839070176110487007965644631454207016731973184119664117418791654754374590265496210878946846099948262167866010412702012781695987142699762911028348075224830335236750240373744497871731385936022689388931340774953700497125231676129309281421113899318210016698820879994460221387166537291458343815092587456005304840106681162401759013327004648894255764260978824221664081136252769517306914647816012752978658894056555725991869608136203249797980155640108873988935467106413291549636092777985110385374898917159934200991065988741019393197474520095055009106824047977929279193336332689689810038356141212360957647157252522327381303812554993792384488935539721799967505424187660060882971985504505336898671888687507604133879531636029356756830084857804931051458851305452117311666220866291940232319769925699113347796184513115799091736398230209211748076416137577387187407113726023536053190944294104471689574297033996954302731170719709815491627339734688014739803801092402331900627331038996395644220437580256983948805826715532920158656488888819707298715806272996369491394430542064691859660041708578095951449111586478541655844524523412067645035345321013583682730635512924919004491780590202474963568872430793149320075826754045015119283900821636942961479376861562767989493282968735071411662907829005345993243820139638744078619093787599062306533534314462251883072636732334280225796390293431487775106492168317973308961696670491514161190132094892456921233011705227589785862953490084752379675762820221085282069111586796472964101663071240434897558964702666728891197943969682401249538224941192411943466439428073656646491568395668431559631589589023722840232115290314458210219670130222213822505379835489877198572695503553354455472863616352164113054473835887993248532564322829986437709434779454974508566341363398124771918135197543952005213483807276090354254110439372527260919968509738421575133616803100041407685951577563563840171172190080485225738650378646560983399594766307168932641184474762180499215362593103158264503103656181638681864910841894554954350014026934173298476810593205941986757691505315278307245661734692344586684299660512880769548250120631643292856239958300681343272068376940993964609672734563964066094483279957341170191539289142216854470953165213459399811538955640595109852539210245252267293804531403443734171683817914768555317379672733270333867207257631693432433336760285)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [20762461737822412791586649969376493230662094876816172821970772344385106056,562767653057355543338704625044337899802228172845117591,8385891510895117360799308446642115066981150875,562767653057355543338380076764400723593800977759400224,195419913198023165058314682795801381362037455953486238049375066919909630701945,103978246964484831548567962,18823551887847393140925862754808261,170821051306159293038849773090167517663,280501489063853815576654304,231608475156271391005291686671443704365307984488537070703023675074961260573167,421293362080671415251875626631263859296726644965788012266436588031]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1033426980339145089799600977688024112072340958428800655750564912810411707155869716774834310718208729165009922708839032072447431265805684906243418356937832967265654194679781728619783276847410137961721783877069184864687791059194259218584006619400531539233140736679541715896925679701817524749314701508718189668732725081347242119585450933844570258449258805228957459968853193673523360423390594408268096112243760133103767278905008875563586640100940178877067585543633401168639190006873752647710218128138057769842737569138197651465694187569055819003720173359086006622935592560345009773171344636516867873092013976143154127721204170934760525495073960058797781177221330922949241709308902165989800056551085183232330040996117043735230561012716169228089398813580552067852627765379779334628575398048382845200859411876666797057517047002596753790957049023572713286575461572350925649780731127556171640331028136614106024665764955935222013726019000937885411223327803016909713955557979999034553927024550958329532207014830462188058796986862579030508497432750295318994127283768465328309369007021940806765517987080450505633757991839262906654447584452172755772462540791474887311480677635544130011833200057596995220557452773781949674965508250215142371186480028480212278365537757812813914481861822143695790430505877868586956305350485549396753541343453608169884566968741807248780100269969177331530027615563279160786842939261214658474750869750020399274163524353982993993662162707942625807382906675789968692868880364067795732897636087002757742590110531368850260182463170226392416426648350029973503627348683215101587965903354735411379803530483022907103589003957787092616180696457882012467028445629214719498038652514757791199962311635113727323227011554488678710658661187642740610379125392165499117873228619968621312631148095583480190068806269817156804072056452746480545541249830174736726733501724687905964057164580753983477974273649226182296279089876048979534687968975613660719503752892599037809055773227893566675825719862457330312049908506811747986266494645272301562448495330941442201741242120928873517652472176147693590025844352504039384037395183361367052789779348940644385361015879593940056922493208868200714930399918465409566706396144392965685571527388099090735978673253147439814512746912446026752376287474398267124367789088010168389517121535173281022820331052202751440254727636431806630114432767521294868324175995622592554952360633814253318005848884869015578738145831406593088354051545639699924610551294313257087323335873292875580249414969700118358197315971272350036982443126776280507936842995713532573418394380741900170293264775021438095808920903370862363184750464453539921313987399112394553687647267166206539522506229026948648933722569598987536793357377158435962696249067427537707836599173810605454426066204275006710577468658031997)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [124959521157966812860955412815246980023,1023668397326064137003494517412096799306721,8385891510895117469753748972374194369581708283,2534480192605275061839473911291207488415321182651449785715613326275583]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1413121648692258463654357018545427777540437105985430083418687727931400771957555703703488644681927287998740362783571646370955735061238661846390781297364521079384336840789662339768793604091902054869285229720585908120647668978290120118396524275861332544670324784100236660792383884639486481825060558981773618958585880715162756388110067679002299329268562725315057963255220206293131770671092520581277484717878487505756427065660069788709184730298003244289416243677689380499296247625426766666371567065021685640069758057229863363448989791803227002503693629813283348071408889791390115325803404994227384942161391573310865215821326939454768262266025321721757509908769597829977327371887520835658809913261990189596173730900123264519844842795114624267741189616528773992281561342505946374390371565075107109383220516284212978364758025634729694434739517947902483596125041663769829235876195268209610489052464056734656024980073713909378411965246067178164043509892780979433695327425586622123738490908559734225070984770808373224877587224863686169524652138993193662519767334205336001786585354940536103770816403889120637198370589698411708719297102181022914890427026439646791667158079130384957634626492215160806457603851162564271991584795294865106899605487289288847805061295922467597421092811676321400649863063842394551927117926898017742055177162763166989212856398345999954820098022126775720964021181703122846446052344812466347621731336871762674274732225819425459184240426192229385661702438360624137464027538428629137505097945506588543755745985357845995064601568780201065453738532762390524718335504575236279472930545786844035666409170409143439902087087219212128847424667564290081699999574705296215145085514992254484734460878363778636501085588211773198850758419994923855188021911621616690788265782878262575802179159346765197182129806985886389710488742719574513831688378987947891875014477879063967094598703495312606874043084866293853914831018064672332941303382711003143943047137522424706203080937948232265344711607193817549816922072703957459508089586314563386310476125038882311924649694273319190523159359521830730201209693302032766702752549723253542260305088669659643423543683216314486270999168423286325793635464814618882504535547640408422392978439640346210521977510672082220218818918560685365875215676737085424497405741280504375201336166340402041881252846679983662148876715653438410791105394401627455115873989883565973205119540190367312427553300636367095302461059679695153313933305576298924853354983956066592340129787170954122894863592319948911120580549498987170100371714445048605681719188816883734692698696154303727039102338451150532897549737847435190292564073556898965783885275517098039577726389384933740130665982566681083324772383423317833146125401678551734606449636162868772814763482023897873683936936)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [15253847797603370710565844143240286,15253847797603370710565842263536962,93544490740594332198624013169834340627950794634630,15253847797603370710565842263635402,8385891510895117469759795668066102908525409742,124959521157966814484539162260279850466,1023668397569700652346053382410385868912112,205415504264476691095460265900410035590425337781299396035867257233685492756758558308726271]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 30592917966494630150325462326794708034132290169079657953724900688502208069632509523358562838221320996965392406889698314479225011811273679468906975991663693280210057792117235381721961336060446046566411135984251012807976136102115589732795803925747277299111731449648985714847853469412327870358746899322902627451586271159497267117715923487992324122408456094480209873460103507520148747593336520975148338327191445920291988783693798924422601271313195225083373129427943222455424108775107936565117204094732939706029431947251935578101434490169829114056170497025948143468479696749000427748843352358575907616971432166486429506695727915007766950601022544331589079252452849171815849984944350746996030911502287376480569110366202039759982959704943717945296588514974615815261059359469604449283755225737067404316007446641123491370903836759048086147998660699932988619731946502939951736130300636881100719313721382277611342995575666009899784850876705126221246288154975699755166004264467976248122735388770915861983900370524779382236400746883743722973954224182777373427611989456189977310274624549184828166697795452584541220073919398124421864781805883209501575274496292177380437542138222057749891178042637474860276821065108152141635526343599718077641647023349816976190355460188298630435329446627403361318379048736741465102057917210296433455006905541737059676805139845692533499284530620994276221753867357520666478840033566363179622855053457505567431767254330570877783149974924647884933535144128066187562471607847231856019932995701425613299069958907352492634337624124339043809488835270788991183949379570666268992284732244299265577669062639098494416395757327701078793846841689766035284104786151930246918386559351224638432757626016497339997134105188909875279283288666087344613869734621011971963019966291730116483429554042768802616229521206334263655920289602080202166260266730465060882182495013397093873667770057108050622143658131871254389628195174428587761406035277239334049018859959684453441283349340992345663419366094032337664671551391927450588870049983478061768979090686844735423244782162089032217270154303045512633506316784789682664865811264931826637720041180626600593558561034739561078780215259279496362043057683242895677345576612455480324524071096472213728266265311188733281638036989032803748063877678501729748752467743297723306172229848628933512483707617965935022358876132831961753469079640017263723475492051651513689625494105627925862976872621347229162539015465337835046652317547801783994690163570332679905210616772055769217497177551828293325801111425181421932626389356071747712966012103444987678591495096230466334699429066697602875891782605568906851127767991351835008062333848075291427191553656512635603074548914383645505624961033016041438109674467520024099937918464961609621267325932879723922481680606788874953162232940)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [1862041967480880213692119447138,1023675710027399900269201555268299595904650,309384789062811356534829084345797598491959752497649799389223122645,15253847797603370710550453396371162,1862041967924052464412724229952,2545432020815600351078059013953,226643191116510421468245925749601236842,9813351555750800246419973827522416029761042286,68697223257266759530696992349966947576930110175100,1862041967480880213684871526294,10883787325280270355288929703234968945903302552,10883787325280270355288929555282689798272120774,12489440979574475023390958146136930258086688714,3833445853596579948906607799802918102876479807391296484350820052941929820088717372681537293004436367758066833911511152639]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 2656610942942415138899698157780761904575745191211938265611014635210199152915972161151976019275236107291064558971981113834828923957151541643392091013868927396144550591313570717131760744625971430435587345849393700519519397510015976019989561693465653901034379880530371156806202210625474686303688398275337483760852431443942362527632176878675417811274725387920097554225252544053730269454653010800286153273208065068017121776364163601316398259934652899804866236090763954160853586534215741358686109456305245261222078882434378391069119198885828203959373113190665560235881611810700730909629428170719547609960139834051965721001061993363337023305656709595670786728701438681701071427315811180163405039078172903565214809502463241841608773989544184938753236879116089390920064773716782766924939873246390794196020241212810522775543349908625007777530088715699857365515023996766464942752321890045256111847943645289454788744804949095734171390035292401114787479335661093247159004484833984235367340256827889684218300247925034584650617995921921587112362750891053397212587577475250069039836374204804870177078051882236949835078416087971556673998121809550386044159752611427746585687694129850476919975623974085028923863527899170707814179591229449993899802570494830134567355160864685400599214634234380809123713506575345634837280673514751258927570708444013725579471392322333411800922756504782123772232163982082979873837408606215502993187689127305684895872664491471443020192701221798243862538031717117575562549412615343576958496572423146997686821577195513308528462677751604422597248110397756467809183170075096875185447973053892521405877236649492265568159849400337117138895802032891683633761330257456170533906891468469586212942071791255809786282642463077538855439856885082941135878187593588352370548622267496037901079804623936710594378572153417718007246192764274093160677171945633534769437102086019388264353952649510001938577672068830709631559099461393383815021716670253586652151896505317589892333238479144694366582349700496732387822238008285285222672095856290180594779354703456551696052020533071338215755452889067448357877140928011200844696312139511819674893103086600882718098230697888696301300371591294144200372102714965591556092024773139809270166930184519078537610989219829351642778239577073923866167213013780392712711839400759105752189975957409690606489234220112571706243867242025491169447414140281233289319787045804252461406832536992257617592069807768260002836143557294813859644959001349115910501746963774377283037891900997439845109694926714147069833622684198684846871222881407590248080805056195841376452861276967230749348997652236342114857379874410334136019766937907465024562066892070476293405613243345125972813120099086316852391455716512320806875466692572906788612870919481545725356108900823243702406695199228155125162566270901667615296994079359733896689729141581864538015725)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [227300044858505885459609838]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 239 s52 30720 (Replay.Compact.unpack 239 30720 233974702144057469066700668903704101025302835335628906852522695188250235417067993110906915222421966758052686787103181092444846782726264654039594641317585397370914656659158386636776015822376777460411693827094268694093081023976172526910517292914514771632100490904416059131299193207661331324566327821679802305172789608769814843927259402151431128986362949988488426639488371477061545663047179833283506801282385845990418977146037263772786580210495781095161466710389294297643753933568701559938507128990901573547081077897647829402398114825574484294045629258524575906249651684743344011219755367246606629779318511883863959886644274053344597924990874461572578500185754769505989113492323914409231701635998953209441419939150994022742559999962088589436595013294231659744850513318847685779329356780561143377051058760195394178141140999186511687863994290529695874587336100228493131029966164794488627465184224719654341039185133013325684248408672062362157116925102709762069371724575879720541505038537553238352421538024047167037012648967856906572085660530746397974424152779236860712893838011237564823973977965545491490928300062548073997542848055425949097780240799249483335535181223832575976825484572549488319859632394939751712880352209089707200593322686408284961200730001581799412516988120967731619017790531985067441245593360485517348)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 392318858462381171628625116023814887778500893590830448640 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30958
  rw [show get s53 30958 = 392318858462381171628625116023814887778500893590830448640 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have bit4 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (392318858462381171628625116023814887778500893590830448640 : Nat).testBit i → i=45 ∨ i=85 ∨ i=100 ∨ i=125 ∨ i=149 ∨ i=188 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (392318858462381171628625116023814887778500893590830448640 : Nat) < 2^k := lt_of_lt_of_le (show (392318858462381171628625116023814887778500893590830448640 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (392318858462381171628625116023814887778500893590830448640 : Nat).testBit i.val → i.val=45 ∨ i.val=85 ∨ i.val=100 ∨ i.val=125 ∨ i.val=149 ∨ i.val=188 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
