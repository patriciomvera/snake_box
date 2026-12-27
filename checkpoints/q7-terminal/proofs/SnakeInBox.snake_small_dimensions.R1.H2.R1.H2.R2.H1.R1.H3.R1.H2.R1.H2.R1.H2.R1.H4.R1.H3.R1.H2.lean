import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,2555188035206958122131335024643,52349276164,43759800325,52349734918,52350259207,234555518615963271040208904,28589718409225,46181904453642,81366276542475,151735020720140,46182978195469,81367350284302,151736094461967,151738241945616,151742536912913,327691245096978,433247582588948,2674044787859293621125191503893,42685992982,249064399554955874580762647,72572331266072,178125447532570,72572331135003,107756703223836,178125447401501,354081671778334,459634788044831,389270339096608,459639083274273,459643378241570,332092513292323,340888606314532,393665164447781,464033908625446,340889143185447,464034445496360,72576089821225,72576089690154,138547324489771,208916068667436,68176969437229,138546787487790,138546787356719,208915531534384,208924121731121,354085430464562,354085430333491,420056665133108,490425409310773,349686310080566,490424872308791,420056128000056,490424872177721,490433462374458,94568470122555,217714846175292,367281180872765,393669996810302,156149175390272,437658516033601,446454609055810,499231167189059,499231704059972,28725973061,34094682182,3624840776211057328787723587655,68458614859,307102580146612414585442380,530028230643789,565213677260878,530027156901967,565213676474448,31409672273,31408623698,31947067475,31946543188,31945494613,33020809302,33019236439,26577834072,26576785497,22281818202,3664450022650534889795930886235,66311589980,67385331805,65773604958,65772556383,67385397344,66310475873,66309427298,67384217699,60941766756,56645750885,302267762492004626020765798,266113224183911,266113223659624,266113222611049,257312835670122,257312834621547,257308539654252,556419732115565,547622564827246,547622564302959,547622563254384,556418657325169,538817880297586,279308438048883,266113760596084,266113759547509,279307899080822,261707123101815,560817778692216,547623101763705,547623101239418,547623100190843,560817239724156,543220759761021,543220758712446,543216463745151,279308974002304,270508586012801,560818852565122,556420268658819,556420268134532,556420267085957,560818314645638,552017926656135,552013630640264,279301456892041,565217435029642,297428516916237805762154638,3723878398533872686337485443216,4864100920265314454,3723878398533530390769667051672,2466273990019768437023133438106,2436538037502888989452999004315,2436538037502888989459441750172,37931045989389130797214,1742457076272376373774558372815879083135138,37931045989392083587236,3169281252668872081673844396198,12667340543838663990855946160015074314336932024,310730683789144476093419707,108812621969224267347792068,4486062474085011666,112483799251,82955899092,56497058153825019046877639918068568280,3060318349957280364976253833435,111413072092,272040779628483008852365546,112486027499,9501146592744493057628764240038935237640098253,2535573241236087290407286215119,3050424504443971339747316077008,101210296785,3060334074553449714211733901778,538817878430163,309521760131528172886528468,309521760131528168855769558,93911516731789350341318524250989293389486550553051,4576185047929950688,4053716909857444321,19797860331229861368527598199149028,33208048925561006494184,2466248599036051936418873250282,18256347678914320681948045474828782,2535534550739270582694312940016,83493556722,91354736322000404238871696558070799905470419145210,101209510396,46773449817457148903807969839036476311373141643774,3050424504443971346348949246463]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 42625727422948341644539710082389778323132712786448272502371338895487784353117568525325180069996917780444077612026853107571592042743275507026195426361755920981263652042241959334459824952100445383672116598649791718232232971720726029111251460084775633130061018114133464801386735453027616202600272169610569914701938003689529099989645363674942996844242815520305105269699838161896311059272614395057287455679295543875795431725764426518243072616756482214169209946084231642985079491366958579487995174307437923454723260144098662862433236515369624221851613062955473637542309468653428909995979258810022615469809644579158325023861794349117436275454538870360098378462170363786407619735337666967251563891989372542107745237624465161778189708438568958183802873739106051004895136225483828223541706262185701888290263912320299424856051226684927716707858251806428798266737871644037017785647092722864803715174610988850308200581804540709151299353471319354020848671092427290508835657923532429017025667248445833749701448120298431415869384795842497176058701447175000896498947618951585372873334821752966703854810153895395890073448917330375549837716009191671367530301194540281732557814934352597323233863258345963436130880503020673807099056026261014078160618773269252256416337892991758194054479639458255926931348014415332058408380653142313681849425571298430840116786132824582156266336964408157178317868814853831092950997461371102232807097457019570546590192000296345439142371815512626088365464654678515824368521558613189750370584576231319612219786951425557349708961346731802583975720855579010636087985970181334662785858211868483431461776429238110868802256212215137017410289912679284550730281659506792141955576875800752577654425434561241365929559040541781012274288036942146886769182008376075742134115627790211270595219113944983110249008055184225464834743929261350506617217635764458754391491387692685564539815337277231499309391797486315259932566103696913599564800648750441999308421907565310244191126777018038174716289315221925156491392599608888335271882887052920097562219553337770750106973146996504150130558976444332332052711345160797085775596089561675462302487448633056154179947501485468148814767186693014752239541980860009296660507653486790410774960152222877663860886317405517631912916189284676565560729331274613462538746729914586513880415983843279289781257023489328206643092336961037955438918292729265809356644565138265355555142075943649100487378545280521304504808688252308474438102451263585786519975854349577470388318100457811022998194481086698664191256057903238012982650847813907198316745047775740344933389682563154970379516505037787138901980242182751089982879637432410149558334815508928653781375685759019961759247697590084373337495805277366193372656034570371046799043543923854371397662230773994388726375679399958877190716960626528511568624627856155605545640290101928203890636880475637376391297728078409942053060560798739975221311325025109053670204292418564007244420173723951132245429728305471199346313755520423316121483845371201083449640480155220266893649531277704065941530023819507107500354583771604141442553073492920927069467224629117823355081755005023642733515317903236484722238893922455237926339105142930642384276442773452442014676490404137999115799362173981155874044334959893196609586944102306728535599268040372805956550624839930651189561847486925871309123258592493324455885509799310432043912553071395746244841132660859578860088696338475782156587473483117851821972789554839554)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521760131528172617110043,2505891698054791865644159373852,11285206208626699688409528492957591320339812899,38075268793209763009063,3495149591802810921,319162319768746440194658858,319167042135229309839872555,319167042423459685991584300,319167042423477280056840749,29517817253581004345902,324003335781555780356018735,30108185121534821667376,593744332591668,42417525304,336089347386791491111817785,336094069753274360757031482,336094070185633119124132411,31584104822205691007548,340930363831959589640278589,32173968282603196322366,43388579617984232886848,43388579648770558464578,4143681137921823300,43978947525520468808262,35421207775309452284487,35420937548335619248712,120960507810377,116561923904074,116561923379787,411266478346828,402469311058509,402469310534222,411265404080719,411265403556432,384457006108538435426783825,384457006090513040727282258,48110946171231213261396,4143751515256984150,4143782301582561880,48701314047981123605082,3927587530309964380,4215817906461676126,4215848692787253856,406215605132538870822867553,406215605402765843581375074,35421514079465256784483,191337842971236,200133935993445,186939257492070,200134472864359,472847183614568,481643276636777,468448599708266,468448598135403,481643813507692,472846646219373,423142632912737698654917230,37487819673484642947695,37487819673483569205872,37487801648089943446129,226526510551666,235322603573875,222127926121076,222127925072501,235322064605814,230925093016183,230925091967608,226525971714681,226518455521914,512434433659515,512434432610940,508035313406589,508027796165246,521231600554623,516831406559872,54014336708352823988866,4576185049811194500,2356852114043230200956768408720179452232881060948389699719970546520074674319725386,1030864549648870314660413890733314027664908558420752733842829075443552153040085971647580476268,6715937391453075768681671986851258058670075155150916284090151452301433432168740254428472350751657656398254987,12216577480695886316711519928573112005108770274703556356084843482585270444574105181599157080101887]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 160655754911974050994708625673321878248368440778954902115355708238193096532990314717797343851624414394556154700452206356201426027152866740161541098830275519684266333064857190962265823851726373189864709944417240969067601567485316108990873175645679939212356744281130080275560063734270639385698591043616183060309753080980685710414673656977169005997010761063688594471382030613224729862917645758279087453027046582099983309082728200469123285158607886301617863839454610026645311606366364500528552577932754747144637722513889429108343512709105170602993921410405217677318476832266830849442336424008734233279846625972190850730919582457661488759590046166072643891036287715695363547488821829941660535301716148181628304000039257953454716416806847171602457640245318344837154131841533394071662233898180689000221388690767832568941969375780334208369067736356758999770647352871845489122614925102276173512597103142966888936418949027554717681369514119076073100214279333678581834448015454217334373154254005626928597484239211426738153235753209898139122880174398706930536703159881011110408016657226637650569431890279168180031593268290143299062327514119874097768904763119950331580551631873120293777253072249473582571706551974086601808980518770710524861647663132054881461799979447495320611578192381963337190282704127143260588438589007621204188339419419245272926796153955701072491303605329575161800768656314211928075626882977712122580646160538502197953587391865982069054505350620760986844597639393730535345448498531677786374427140054067072859718229060731006577306074198068957579938736040831254431463949666849745287371245750247701277157932244279750796587627266368489868282245982064867003398084807001410471807371943847143628875452653934844957330638716252533823221572393507820597739511336321607125351336334766765101672711758148353510048057387986186200963076858576490332516994381141557613976351918304357048753654684042874006514204048564314751212991906733181700304949614383710986290997923997393604085761857089501426190539363782824978844163143368316892622967617191324728263322318419421268640684585321325994497498942615621291639751067186925484383699444906473184711143222920751159951310044400248147120949129640756625458534628381960209654064043949864968566923634205139795283439727123910544201007614691540651233257029466970221318831284232667379696049187465397459942564496086987391403593059193421040466335341617549236412802343977978200920974594768046857503122829934497328046442677991582421195263886915492955770411320887062861317875114463481616255295000651301841484699913949329207601053103774376955785522641672612989828349187828903663157833133893342113607001049055651982739849976269094745891908624249992199913490209061159775157433782762806185114955249800516803198683732222782681333430441090595146180353413576331716169311638938907187576031702416872620749376285935676009039714679256402118879610687430117170389181491377676575019085648080533551866511072965206539751389073501717277039411580768373225680265616642455973959900115686166315689757656898032373165590745709949750085)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5517639525972954992762673169286412729482790133523949360226,2416724952245224838518158955620,4630256802035930214,37931063654105624646760,2228558066273847025726026191978,111947715691,494823455626349,33208048573709768365169,115169989746,101211346037,27585225972093525728077428048925814,72754697342,582749216314495,87048562510824029707965568,24989077562165678022353924045542529,4053716875230844036,111409927301,59622146906760527680646,272035318491314928902378636,309521759789261203912299667,301058836456195225305224340,301058836456215016514524309,494832045823127,1862241785528995819006381937814351081313432,309518217924313865796752538,3377206820907361338047317939357,31437053366340579103902,57555030535047049516191,301050571432061097470530721,85639795875,110875088036,3377243094290768918002879108262,3169357424292756897252252849323,2436538037502888996050068772012,18256347681333354156123599628342448,2466273990020200852962547635378,2139420334093006322031607289014,305891440284974101402653881,3525793482629348993020049102015,1938453072505084509250413354159590314480832,261154986114869045418923204,26936109643867417779956122454496453,3675141829525673203,2505885650621626425152468882679,2505885650621626425152201528569,1677061052397134644861260334046782384149764,295010370147117771402614022,261159709220025824889836807,4053699314454566152,4090296556919147956344774661388,111411500301,556420262860046,91546621200,85080409565397538043753073525094225170,204710523389267278988221418929331508499,4053730104536012052,272040188684022335027123484,2535573241236033247208534971679,116242683168,1682524184733801670889335132000372021400871,101211870505,13783238161886518344177585848854194028805395772,3377240670830688905012785583421,631622565933907760608991022519300987163966,297428959638095574791591231,27585225979347966233626715557074241,4161763684406007107,205376111140952778430257856206034572619,2505892907718823560785137898828,27585225991437224429762012187858255,494823455757650,85080409565397537748298897181458961748,309518217924318261964445013,658863766345723427390424540610188234331490,144237546115305532049136850800791131501,111411238254,86177912175,2139393735511185351965554251121,17525992727605507268981999009830263,302264220284781517201020280,4053730089503626618,1393946130908349613678200727104864604034430,111412286889,73448664821335488339123983688389620580662790198708,3405066598231119286,1094473716964507318647795918535959311455693,85080409288097760022554100975417300430,144237546115328502820895684005821289942,3733767402144878424183733360087,3367337155239384912206964069848,27586226367891141321414389369804254,2466244972258593059537140323808,309517775202462680950511073,4053699314451879399,18256367485953916500659467195422186,3377211657200935615718815569387,17525992734859062564842389647300083,2139382856949714274574506661364,4630248025539614197,3060299007143878265344639768054,2709785674360291190387134685645335048161378736758223162534076172604923,1208826541209242780960802919947731513284095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 666144669510674867888664501595399163818166442810170068805823742978035573975286288682254866852448289282508761802552193160973894828544840576079179324327794713983831248641936223259221684022310999574115802168551672294026004642634005349596772683178661874115707800469335659593690970401688337579047530440472747247491570007390424380125562121712212410023063579522517692854025430000905774224360550497998089112935815670462881057928094591097452779485531780519020887778568312765858571864420748075302348347542244005221347065245553923583876152537232264371827433008251242570982937861580804785580593595483027695731070140776475103782278940657402459969227557290231941090239637247629434940942985673263128975542402744587732966323251377441111437212886448151413523383982678308024207189708573447654497487162104070808144879994811385284739118022760511594969749978349072633767086924268654609311866758442254428076184655800769385907529780177005956318725094123697883885923757685581009748697551127989030858867831010821324439105884168642668986735360511578763243516366071113093084364261301340804019773433186824643407892993386715932328525922736667696509393417401995314396677658996087800343497433958418028647257034324210077437952562498564712139308284325822556336702918492044938612774630617621044763653896328126716808927815396169163786779220898074326976760160625146771230348833867571361784719262725837696377313340420795747585747021756054894190864235093313788425518144260187953323250746427874003742276256272438205506885467311887911967654890684325090718722333988860878400320211798592827556593893155723559214954282025971253826316154704026190989315312445370107985566291585568466233917379475495011083666272833038071682871757534123454890815035876334079719470414332723855637118358939689554280420519086544931927980544860691208704566648127596570650017405178179758240379349404515816710423168240593029977862431016056185946172274263550786326510226974285044325110025885400886575751335422035878580128037511999265320756499094956998105893563874988981096627810062500558422075623833870843351735854927313970072496281480355324294629572306916956724055589080729952695242297586417738744504910748019859631453292265761886359863542165876170160048895747247930608156149982710373563882553861040025213791316972118113745171889218123447061913966550014195846494321357330161652887045469982141093864190019189569552098458206955490478051041258020064343811324526257172824942196755721030259745343541190382492259656498448045667754530536583880431035958235508284654619961989776246075517120089622721106274394338285707743802889401805616825091103444556945291015243744101681878737445549523112627626850032327709983324794997359757521604920664376459604096741613323697641329610653929157169124903634897245728117629545285346676402325843808951837545853339481127506534327593086260433815567875992779898081845327986060035548967241636906332565631399869457931466238764784065174594561306192663615073959606234635209305789555628808762733971857809911255231196919308458434549447949991671120109364012906287236919362671097429656826203434269655127547437294786293295170735194871035306737124080465928129276)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1871915254761371240373185320559,3050424500459384547833505519216,144237546432320941981885463717309191805,3367460469805146348886271071871,4017560535131854467,124239058379833143089262862246428638305483884205706,528174730519450320312138233037765252355727,2139417918749313500310255081112,372358007887384040822150810,2139403400275797377796809856667,78930053990623255290772324348978373993396563220129,18256308046692092958116259174454947,2109692847745798587875999356588,80427868003064573115442602205338277549,1687985307649861127426185258592231353816808,16772033388522971013154644739885347601294038763,601680133972732404177413418404302253876777510249043693,601693289048825493704716527997242661450055691324790521,40378953104490319416828055715865416610666824246400445858715428,4583561212320032778556678674228726171456587822957019254573226678425394,170159439738805362881796425321022396213,409773424427480124000651934053778735112960173366427269591705655101,2792897917423807338945261934398,27748564899480122982871284213552962,2535573241531181147978834253636,28632355569826340673350,297428959602000800630118215,10385792183275919045712803044923208,13114200877366641892049211405106829950065380376324122326600522022900341911608357164916,4053725707564357493,2265004514635331771659915915425040486930297,249904681062567998901591993834160822139,10201415859687953944376747136013281606034132127980070410111,48111000214426741708672,2047355393377533741295821723348034494666625,7994098432618692665517612197330011743666622699214740264857,3882689807500821550617036274588662585316697467805413392016875926624171,12550146204843882754532901558906338358319382990449825246626782371537799961209034684144420837824461,155944885398445460702724761476563449863077770942978969261938369435933039165250774421264302240445003909401906884454883446644400735527721146367]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 165663271544478949743853399064131273530194820958052372250361323256176288104333438952419085136743652637379579359492468296605305571379505177512888037160222633825805342107479408549082806081550462649550061203027357835222994138061472739142926764499309874394682036437437249816410558707776251235701762109690458424094038772842073982913093650793884428451282966511647464259800353399510405834533363860301384232944601762123112272105200222423402722617085970207146428768168917807203592707080744712619637616935731825289554729845900311373233125027958417205053402139972441297538686385766978975740221636915085804847157975552592062056205067691751001227643312622358902045789452561067462289289088205417761428057412220650303158683976481917964598257424572487359706601906535829628208081870447361264945451361283979524838817308751537324618888037853479296834986100770960224042831541680540587550541678737912757504065964791755367495738747791293382658156045544576337042577401277210861646673601195024195040894176849123995324446614952898975102214383778140088524910038682829339812163353602541269444492638164210357206460094964257877149055633351542078633360634576992643764116769165477810200898226933734588157952180991853243545686800486784434024585508364834485515745004888179456123987666213533152553693098093346970713147113413834287208697984888173827277466542519729714565037137450531478544452662244667362296214739983829477141809384015979861764755083209416510788034502573804320482814334210303167937942631445213475901708838731190726402488153400400027522809288063909799515047831927983913602109828077282113994923005916144740926762757933847776317513116084711409697136712476576137710462412626714871870263640558661926397050760948414456879850952224444577828549640419109752526756922881884993710070498234184340634398900620423928330557160844508000477582343542556495580498539412554710561210989199884333426558587235970226087265811018740399565558488910536372369056189885849980573102081374629517982949472929779859615019074781923611016094228756556127802983002047311049390257057418142608370118154085493430298830676343242411587081307676214998351533235083339514271216490653443381222664660932580693285567452591584697829112306203498754531326167286953700288796056760803470333804515684263536702822473850434154302267168542334475273967576853195563641886424235843167682259433136192014270272997942328378385781567782452943600261348053810234287794885997822575342430990155404512540722687003116563572626966833048880241208477211958166007638269170971096533128579270246668992550657620837206844766475856857119627973843587771056428316140228134809338486190200843126144086894063847012187402063374406030919342305213819868732903241691347718312407467943662606707672822793597289095202083886054114374715757153291427027037819421073814296424417725731863728895389103775324010493684557987396448887223147902718978921838445066508795518066376815022835197)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [601693289048825493704716953851034470126101059380353178,64474616915991932552030775886037522589,4929071421694432256614503678995160471315104916756054284449,3169437204099602368837381527714,1667598792489022994258654609505465714994412912631354946803143459175932135907563697,1267796893092868020350610970802,303978752162916358761394245300288226330525211930958055610990891516733625342172,2228560484125450120626186361053,4929071433388006712355846233954370466790112493848917875088,702421235050549459210682821827943744543125,3981650504697387414,1600891689052403726234326084157071443818886782187188299246808542894045259662498201,205375543203773317159314457314769279388,3882536769148380303924673853769074435876979571620945414177211967609251,1597225638645457735116115837445151065845920769474296495547088027155658222940043333616614154901649173511075765180145133565119847340501,893764242834680512668592594776282846748321960891284828880060816520727144824693768055245224433127373576703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 20225246782686946876283031709878325937880270112033999314312561005269399025998631161042017090324080574735345526373210159011852390472821372802370602392050580308861109092250119558739515222230730427181015689391998444588767135125863564625618917108766508642974485899043033566302136912695254735732222410075400978598746583672398559559573509216986417736354564261253294342714109457998107214929357734766941887353535707164620961088403222124415181265074202583182272668148075412491619708768942920337472300225529626873894160481440908822100661183563688539005454064552985010010082980963590783860784680139315577263161191106990017016056395212913452369345063317927892774965295234630568571877372041350106484485148657967354058074907249172826227277886942295535068121595585406173524402472593598332668762461135567346636686506600127840806343844493279191254368031415721569192796976765581830591695044546884892108199344078929347081523300959642261068141476097348629431109962902244912077501069528752623826998684953936407704509478741256510585870873228665156594757221771381343295203989681363044855645740255054279705662278899833564109178137096632491666883314376343852355997465293684563433899697187925124772858657920363753927174008127015884996971587325847733692029285995492083612095306826077156314222294768095977901550037999474951568357741688571569556403960048009191784681999006407217920141035566057969453066767674737088907216275329903482670958795825623382723384252291767301620757477402223220807276766740293763182554970075340328075499455442926527589262979280929610260905218044629497368219464503857127238715909800640477932208710938077930211701957895749600303121284266616568366744897044934763864055656080443577923869654039145972586149872191917355373379101267762523212110118096978020791575387469242994824501807679197433494881622088406919013827328375200444396138739523603559502568419597576994802298312051100570196124572177695159934907610554801726612635805900928058563278689297429971368077035150586926864433328762686900513477825575538242737915888813137757369480818739622938932303539222727008204141056671381297093200109658917091991626003249155394759001452932536872596174399797540765736334406488350379168470878057466789544712998955067165525805050993332089467849179504087629377218970675102443747705866983655399918114005888498290135750973826304636128209381386878276125230480621443976992600081015447680715002638783244698275109386302519969697630995309948768240086650011049729006505145933093174372318234675708344813645952166865199105371859941198057203646275056426950217849473867289094593355211889320382944344639427338031497568542707359560223902860287682337884889308161166521751754138640450100245336039082082731221375998619867692389652814305140448397137479811843424106876025619187323119746698858879912739792651688541)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [64474616915991932552066811280126253641,305890997743625403919833879,305890997725597811270818584,268412967980839350561250076,73448887823342953664903149549536176760438254640050,17526121473371511968435389931461557,27499267231285756880441759164353832053935547245177154937764676759294614466,80426164181598482944836694404403698630,205375543203773317159314457314769279945,1128497398848494645628619850880445023064804754603776985,6106135773694549688840987648825162039308446092828563086307,162184071793822152445179903528305204200,14273173885167586723655541219910561219429800937,673538884848700390495872426960267365342807285079612411,1361285005209950268705119863755524828404735]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 174413181486584735285380108003129147150443045838073938736518517679111205251019026884119574714653594718959365541489303849131210999836665216045089640826686424485677668882998268887729305577923786305821910279383661771198001093086463396066061938866644274114753990518631010061569015460813071842079175163133032083114894415809449875941841224249236617310355034911646866625174429732126118129857266090738091498736634044216182906706763323068477833187103046493000567446095946497131213790098935786215862710573292990765891411569883889386252441101738095564921017301074284313528576314509120460747829910396263760171505183510785169701988932632920730998896382399795674321914743637574219385871517443818508105303187577905542130880957045534586326652673211001787381518784618752719050792447758281597579685476780208249971362049174757136854549852700912721404125791298068619143144817484749936948244153104055478946455783880187216806947113904365510319829262264115711509826173947678147846125287417980752593114061191228829750402810693882864244334202199476146400267439064525637200952604549954755625472444632406599741151353852667353110218523036848705764461830338946365048041047833165478724810517052219006908749675858980556237150244611221652501284401033773588013394814763122407078952023724081297882007721718059519433508507656798173551746959149989744282134077547900012569516605292619860121377282963993413604326080367319349751772581188392984871973170410953527918627492988948226342345952070043725380736075149390467568853711416492467916654678326701405214198596550631558825036051974650907469767768357767879127267158312679115682761444582013889636548126281463288172060622641555222490099676228120221695488943347146919957915702878680043887208354226669815256754619219946098191481572583371239247521729788688093997420267642430671142575370694918043890106799024104397390601325542547003578880557560465935671244117556635205880289816467722994157123539627023530703620816942641556332216064723717264186274691523091995030892474620509373568424666405594877207351557330262769445217339899241103940214036889268625420498886957827933503319416717201325873396912630465180154490717905695980299816230365986514946367206614499138861185311834930428413141120985030649869152690438859521554884682128902042389514893500329788552823542693679237277774219143003563033260341442830997613937571238069405433382563247452141287879163401358476645647390497882980746606056808553192822261144121501574588628510453714973771991949424744077019392331016179630769788142682697984345325842172191715869300594132064193751606023270911133376103812746917437621696211959935764025636095493372237028097458450418094964509995518302108715021149896020641457473624226854681438102722008516249092765038648898205354196018485165650842403658170426274000610117427261273146397)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11062394777236782609478217825292382593286937615,19797860326394157027428508328926226,10200963858888427987185271623726114710689613807254853950490,4053725705953745947,125619916038309802910863872512055975092,126947837663289957807561914,43391814820897157786889970144216970662462624037851057447509199,2139417916094009312965694856401,82219102154382371886703177114598433774484549410003,3033349469417879631414605684145490363148164898425646127115493307981047,2466273987216133617575040687352,2466248598445702049876606229753,2228558066273720891951378472187,601693288781058627735010041499987702994409842744139162,43392256266424298301531820023732614011366194094116237142564349,516239217461408980869455359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 100797827652306596864224710069938464720921092715182307518403452848365620331717318529589010263422993740121227580149802868584011587287160011374025739947487094465674639427438842328959654984744811139150653003331282243132331210684380481117560709564432072764099880845433145074691042961885353874622669423713804509967823572453199840469742281157174199548009149493826000584614788225244113473017447695637442037561372405243654221091143740961661534428310880042989226287411197919293485190222793332998398853787311840763005553878190663394910982666927521191934942232899809495958714813347748482734683993718382269345952209490408456632627402319399031244959442759353791126074890826275951689034710377046600827047107435907015874485027894725061817056987990766394210859441842349871959087407743295049418649198466266260836743476995598955429667881350181023915512171888587242286364538432414367672718827531578416584428886395626445737482537833379820026880184701021148165764285730991821954149694486660906183059933662052397300750457308599881368946857175776176345460296910159733340729114441246781283517645665561842226697622510879035751383708479600823823887156523447751273213214657988345107220688223567443094228596961110499863601166222092445262334540677431650908549013178017233814372023169576669798870422757077462963226868643526882063490077319555721367016883062150932389714675414952888196706314516634969407174062181416913003659559890504779266940183746234238459202945207998916255003707587512964189995399610863267607119672235465288936286530058919469573084109497229215886374410816799369245802326033269786498788165410972575291735741686679343969486304812809231096120453372530721367058561866092166792297635312977203991679921818824763520586896968512776719179928423424544193725441551095788193796747896963099429648584813358271249039337905473731970691001165012199395804419381216418262603011683165642840848635255196576831818703223268131419226407395767426101601645319391394840656749069513250161696652326881238552845152429198778572144090857018180382392215305778255164862778886117413514172580747567132319961938486454598440889243408623326885143347441574492671504983481864425845712763845084493560663287258869665101365145064882823888254161008615962052257432588122785018372210659576480981469823713783577169751641616774287688063294980997875916759746379934602493947848739748268171499631101277098182717877227621516250717798280850907712022365175648585502114627296875325306213337293957380009805582466964713441257585353314820055143000193009450432421429670133063950190784637408305464317821020422090145612658677184278170563079718731069918723352292325765890958111799136851610359092216913538669354439526765734919353991498969722128165643569590440608040173896206810638113365483953208601905207712148183559246253946764201049315055432868010994867267312197)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [116066324010511268015775323,73448887790656570768433842956541467650678621118202,8730112364581659410621459530996712753894181906532100873985,1938474340153017067907922040321053486096131,33913218945533364501317733648572166,8430247982037016193049611975205794662203137804,3405066598231121701,696978715159736629234064565714914112053039,696978715159825760916893113094706848997168,305894982708713084797329202,3477194569873760051,2139420335421424096917827362613,27585275527174011304745961651838775,3070322219674024808780246228792,601693288781058627735821337884133769811367732795580412,305886125587080237544415231]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7504122997776884108814137634778545009816112842643377719651463915520627719201875679001849585481485489691283908645871352510496813357790480628684951038233151342526595441255145998916428168167038909304022932733663651958505242597702228716340088729353846631885412349518120441031683810907638904091779381717162421422146905671533082956586174445821017602275071966330746350856051347274439737221931776195220823112289924087278795526976581607620658110633690754859617658734953320789687494036209355018700518326012531250553466154137033126027724526251282420976607528781098150302830500569441760024697580457525221404167605654724058471826204806923968043292366183823101770247788595728755089032443101592744298730913435037485458162836901020551596560007905590685124494965865328552300538987624890345905912135306116922311793092835427944233195423125106926027816145702168724569738002775173427495305058323846416576301175473831818156908426626439921982188579725199561753179056051426585088116744653494113335841155281574343112251432356077729303152303082398040662640783682581214279682452896606972841987816244678414645680249137433425222206805177558275850147160731663301555247451131390306925295231612721916262191585419191822413451135016310294153981210421378985638408857026588805103905522124076731323433633842355691960199057968248175117951097831797686260536778177721551206173132702617013764579025731082411376544933502798706918619130381953998201316109198579676239299735606692112239932612521210338317077273764348199601513177761373129080747255935897096464571722461495817035059621343775825964675397407242899350024528294700696172350836970337576323849152011501762754424020301723475580925007721874628313389027070106868971305687462322704309382654238921330580505363212513730071021900024202588420877849884372893886500598110791806278776606762433941229559133207049115827654917384512127175127469536798788112038667862658413631134918090467296240861227249535090666340730078605004823026660913311381450732211205294823805471454527007737620366070654584378697170235264824636721344260947555214632507562070562868130919014815170156818507871779739800871612044023613478945349821493795207909756124584514116338472374751151114391081063457804949556725466481192973738055218062504283784834817811228548180995152713345137882752460259198028546231750856502630134607039142531614366625855520619728265705088668080907332044846035623917187630084057969178016186677538837021225598104139134359001196062089651202323372124531024528823463634322579918745029698070982657835704453481801414281980788674479255406765201798692213562975267844762023792073460804595688273841121374896715323363132401795470790150292455751737905334438291104314718198408666692877280119173259723550170229887431436570571580838605504277704037443560919593664118874309539433365079335203118614556453362094818957668767629629)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [85080409377227022490488878101558861824,27586305620232762796309869310386230,61149761787264295569414107316995104840,3367337155829752780159707652169,3050362845242548155356390498381,3377179015613888547929759293520,3367308141019678094922330284119,18256308063623104982791642862755936,2139420333945648542224044269680,1546306885697102685923231683514585120645235,8965928685382882173846025201310150652529385838,194660523972745386182091120,1990792570072968630482493546884,90988022737267394242286567236072880618314481705378,78433863720403438731598630887294116260,17444863060174319643074336070607286,424454711452088,646599755606322755463584695657792692124665219526074861,22828894085657668189629873117704745363009698893632468724757103186228187059644189155839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3240596081511452975815868981498855106685969227730643180448150997466878952989037596539131020055018075229299857565997829933122068456756071955919824608850059795456612798558177735099708729964112705649616431584087681834388884550587693857343774289091139248926894786723366525251963998708106667234561259946038721101525212690833214599950195297643207825463417526511518543829901078120463770176481103783114551316244330489922840040274732357690572040643519694580607075100782579720591243996624803994393955791890152886141300860030588003783911232198360600278654560550574982135025641225523200483166759201234930530814089486903831028912023049633980233562257996682248765631912356867181181521204858072212851092492218495830955102521299149724060872088328293225511982416815004457429373953584685901533125029294722694444672372913775645489801958618931827137251824599917136807308588314117849501430384762025850423865086874971033145092936573744881736169975032599342318887907195109643173502378155059074969868197132408512475973007626600607469337894420132736903287144136266010035293174505009350900893556126974333797773480549508636831070422758209525237207514464432028184631465153558821637571111061618929593859081817245455468650419063911002817558363786021507100928464476244672711137752400638477204131881449466846939942961745811998173716116529479088083910807418662555006507697661030138890784949495952889073987875962352834884446366099704760712665094540794970265825371471327996636477129022698624532732635772419749257318624850943831392935561564564238230661460323563348910239580387429111451186709614578030944699221914946889449260586441043100219951362654218550848807953456879195241768911088052294360519694228062725355700513477863432831880332659652837478410140213370205448089237045536266650521269611065187739355465080234737036682610514480864615041842509461158383130023506650994419301389795733746041957680197309801862322481170745863009947409691256924206125178378677221558364527497049496754965760738826380927901034641512147725335334493706101280158512854655409861223243779390856620735445184239289742996954354273956464970214078103083940378210989672893010554158755811919741605771586162333325790925469416523906885974210167031795123269206648737299566935177818710701159617971256215745314782507047043169306032848412809331216476287161285478089330236732623114734115559755038546014018063492716368249319549133745459782611564860107385953570507060572558604146472359222596812840086572911933877191555798007248025631320457818293709454533916623942747164756709261494885720160549206064793697246314606476481227054263242916131940487944724132111270801162253617178589044848916247537307086128135966504825633165904961028109769487003183099355551691141324641201221533249855009325759748415525873472374966800338065799513124097356634168222436937936109204849053372187649292314551299759952348193643353563200965126382582978)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1094473716477402609112063569146008121287231,2198839033699035981790621639236,2828597056546415173,354084893532743,5174252061460043759619894924579460536733410029,7847227272125741885179029463032809886253693439553363649379,9545748060544678375525953876399008051684877181,3060342537476944929570284118910,122967302034352671436524278845081789321,15879486429818457948312533248408059456838050699,10385792149421420763507960182350733,646600120624892948404996701135900451993021038283334559,115706864544,6106105832274676908744843264323093080868596086879870657462,125621863248666956614217070245841347515,112911037995310354281899127650881467891397134263239,538817878434760,340175927500694250841953565448895217903116845884432540514042802768352377086942,45200404833240175778103364346855869618205819486272516515996658,309521760167556969903563764,114096776181,95841592310,2466248598297551583750014247932,16771211303547336473692813850224452088698250239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 122246695432284763510446981611183382868074777397286182937770777351261754410896336631275322490772283176077186760374527779339185260335227026752691552489035750285616347580423533928738207445759009868747900629207893074959811448576399023316285609149089361075676366995663070647141921518984568757891551392244882127182352809109238040690996067850449702752969059271679324051872621024316862342351350553084950312744112887021421383183069079077508094994224648168644140884772451081993438923791148833322082693313275555789585813636211693755309828839690483429932157964240904765270912904578732914169885433291807964256708326760198932666342372362980168191376453232936382604644712188723873872061923818145591934890182064106354423278189184563829631012332237589959195888131942701451353242364899429314685648621278871738175931415713682829148120527694303449569324230587930547609425380568535415182069396308737100072174671855105649461615313837656846386641698313580067404668863276131097443917466857390728246324445458395653131698309488627520830417017441052246197931371813105479082918165978599613187356773937069255582690348047747538381576117729922781826381134401537907451951801157119003011480563167900455549448674862091984520085346335255683470291602911546935405344154018882319755785904191317352650547684945312774191546164507014854253036566744631685931046999475783855805907596408499311008415899117571162627949213547608294142158095637856849305888471841939920896712814650307186147494994618043410418779343257756382723671172350491343226617260311140356351331428980996040680158662776341847933489574258050082392711378271104425731250462734142892975865841119239280800450743021809293964718885309031062836846529499961323512188884721543322507917438115150347251050635128972461650661267431261888780849733264482400028104760877573590479069564674584631212234432886674249300753927551102051462106564094151756552007124647314501286828602888117375152423125270027393790025413592707866098120103011187344266977476744146573511433339575332540022606235756728204424881781701715836125395898535375914517153028254060757250739934063134889597799421533226320789244474381263084131314866092130430220287252254217906471464277576225968209951824307998088196095351162624898272363545317374560902106946001801582033343625366345226766039496691178974971907443058485122140374761158928407540634934986705822322391206513881142456761886226721625275131180291333806358276473325717024924209841687238081869286739133133786185154847596165824953896783757183469955509859208607098330314288914033953021755822370061799986653905527164116128509206539244671002626030513671336171871285284811859365307537811797887040311301594556569125488492180128860827761329448168351360482425909789778969456562131725473873494012275396763629800906380419747354811139746797894476348574899818726160162488726781883875302556514934574642814621057320)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1029115573571670948666455705509327125259457,1546390636878117639744320353488343776240836,1938453072505084509250413354152988680791237,33913218945529822276062633328780488,74902381779,1862103543383396468003066148295125013898456,3675150622935786713,3477194561013228961,305891439258179782158493095,1165252448796957809512445487491815909270963,1154363413055487778681617500053999326504443,149555675657214982096333172948076242431]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 74638161360811670357118255109414930139518357361078038365024049243432573469641038120227198434020139169457975732902998992358893813569081081309154291491179110924916141286179896104088526054726331345090099237575552144674125121363344259809968654243197240573255144033504102050581600035157441958732050621863676955175027745898322423023306720856900234499049640327417786074097037904940906268679467816842055603766341602102917736492499894296567314522873560387437866142829393873364829369025203419700942403082646311901865339719257266086053502649963787071746192636110513192216338708624798451749139370852112456950903476658878891214190641381787219959925691020709843244827376649388721174330255814118296292636532872540462290036971342245737641773570483670432740016861483700931018283372831393286344904460165789765797567577539765180824376634410396270921559712641813752591429609442775512379561437110640757636886710860348126072109081435183725782204468003839253739939440149694523722806786425793793517500865014202974139980707763377472849843280872702397443507088790398644857315374622912245266992759847468174847288079479601626903879204361473285686878688240381447078685907151439208298249453389392944738677024336626644257669877308312186252813853045642317621759891101862815939477114871578735319230445702744820704021108048758738351654286863311961702014843589433378339387827905044555446082344857984529591467110014891435472881545100093479748807977010589274737833977734031341488081172938638481409505712250800809708508392705732127344671995078904467076991920182285879702418621175079633784195421212893397935287951670483945846656290457418146429906972864319713947790675355071287911347667231658268601935502798646314870486571614402535889508702403992621013918559186058798306905799254557397522934761891774896620412848429008725031491872625928166840768126129922338299676682966807885376314731677123800786331558957018699435917693179260820572974453893460308499380720554594968432305050220483365585198443320747104015302894739174803448411500008521095078024284977406732533463796757962218434777902741792337943799400121398668495634430112378047515584541408768945356179311361690912656221113609195786044472855619170825914912394027520240012151768885322635037291945524693380699751660420820498740997240966554269991812687162263710339511425769110478575017104720576726657337123292765993080809405474841479441627300327538473539654614888268690158294412394840613990310994451452793585509653293053849794386620750987052053320576592867993907865744395948682335153872273383686181561113006296856762948901407600529283661852116448315187835670697695030586422207649510775193619198649850967031289127221299243200073081561016765019288479919706532734542126919209476231701769044149280649289690311944167974505577814871775093819793540057198513431083163439478786819502906825)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [125624459664510613850831645441553245748,454573966370951908428523061,1007348132991891566764310474477054397654592,15878816667709827574024513750595838769952728656,305894982708748269169419863,79197349522,8519255838524573899576574707508902,556420262864551,500523181806418801598277289,556420262864564,68701824738557797052400387147376971986468565993927211429144245,301053965957243035391928097,3387146615047827863366995224412,15255103661925854578414432041372850054903834467,3477194569873762148,4060585995976298829747197257576,142242730278804988102670282099242739561,353823858777241622019144893272796198065038897830282669828780730283,305894982708748277760403373,80426164161795070421913041599139030958,170159439808148147086395805379052087220,673538519160688595773779140587922650808543281458587585,2505891698349759593853337511876,301055737096913070277404616,164834656912913572572808377357363193802,6032546050697752959988267441069459768804636976202476038107,404837312490027579757479435045274501070015667705664983185540655103]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 113520541893183897305264668271778232894300284960670451022803337581180180969072324594053706681733881044063367097078612602194377973165794685123938156048328111125147150662756599776004972583329289401904821915064229520636829414473329583684568656278697488239171702920175858047581767291092242112554138353686359724156288316149779332958987853611702086430564931621302893856054880174098302736719298546886270903905513613386845575026104870262556803126428292588369007284323152588518717292598942700458536248143891950187785395558200178735213569977239480783268062126283531935813451603272463396595725064094524796877555439880119930172482633356655010131096047400767290960214235268791627492353895392171917947286760520397981126059206576431760307122971802982089753885434170633075553476011959986195588318673289486523354425347527667169246841756576530918130976335204825993878413145949130028143556679263465872344928710906720277151471276327448902414041005041588748496912702294899498218660023914706545042702721462304158574442337827309685216403465552000330629292220706509345796860091097192985041494407843672360236856851300730719382422160423938769458406645251664543281892318726162665100428034377256686297047925892530602776777068060490135502021267259802286198650503810605824954656736193740626013072147044530806365403587325132842915252306353673133036717059833850200766776787369581038845071215228647162380747465455239047780784941217607874333585713087624751014500519418436247155938546934719873291697645072306635786219005998794004894853976597643473568034725922946022152889214958552136582634670828099883065233691758696898947185095956174324909284181705495110933436517090532976476843802701453331572761765287096117309298901194964483650737748163853067124228405062770355484072868039409412962165097537909485437454784631867047845436567729089830487122372124171336203758118515581899545537145080234690621102434094248933756796643718668586160725729043310911511651052878247643089325082265639592771469986254933425250034921122980458303016898687569860932831798277075474551661792582853882914464327411368106787059040847103165104784712700369272084555600441316559287268567410206563602720650432981740648574979385009419458534559069704379955107930820904155983898263522997428921028602450594907213859718668911597270540126099242691085392474464911531136965736617446073426318423919289160171999946715374428750796515404859067285171646341721155574759372876853557924036201414618391048273175513758071057095097974051485912106262427727857934782082627253350899070185136631583059960562882382412624270731554899323654243584086257675203528620821361929754496354725523804571387378462467015453363239582733807490983546501568047320720235195133813456964450868201075047100057186142994897102156964184964581459834555590550980824453570279130188785871035175556696951254695212912906911439754793974420436880352570272730465496072488)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3495195780149553289,2505862680293238163808900163869,2535573241236015201994706430350,890612472097168,15334729818989701962926649245870483,3333066186584500628,24339961183164980600138593871473058,73448887964881142631954368891081544155915041810893,1851306234759358400593474236483269607172564,372377044927268109079423447,127329805776069047202475657960100215241613773120590174063315570831841274054464457939266046,3050487373456441663931175021055]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 863834431868063695794859817773794706938484575322837144877699511871144854415515635608600838465256043789889132363104986571682786170166096653962182709609034875711356220914093022245176093796093567285605195374636999819579994609401745129929022520611525338783220773475514637500157631513137667599168318945446166170362354435413903759151909927182454155612512560674284177367341261279090254612748117621900579091600227037786377266621874955810573095211183051549478907168507598443833900022553807580885232181104426167767673391720621835487876772134917860329947069210282572758510635311167189541339819603058698129041341187136746426122157881559061513890088848340675014320681681767124252055022339367290530153993114719561296110868837894298651815567956894292611317830561689696466933597823620709113655482478002180302450830181973712158476070693635490096918493788249883912942279512611177641398535345206252215784059784131269994689311359960498426761051536008791439153052078498103700283399921519984973709511483346933764494340572639407512145757145792268426998194240892466483652780747117235470927138147932386036616434241681932288729399456851091505302945262354634478493998741628326978534890637094983089770004159733358564836594225512758965822882080862253338654415552317949332336068738943267140569141547299452289382603763604030243023937765249319248438141153986147577770956615270985958730367886182145082926608950807861792767649379560881680667782535699667720402381987278899724521095653677402693622153183105804982739379962389601901009075715703437763793519639321046293473020050105185922613605058620449284351522485578454265855162527230311081370178817608752697840054803884155518894019286752424883762015881197373321981994531855616560172352664007713697041996178608890236456158239928682957125012739756196815732845181744395889232495702154292604082844501505972136860600355228671458860833821437239186472268177852071083732191772868596255950786371030294639133515482012936247753999223795237730756019392247611663658502241114642098740595257474288708624474024590248413413454476962294994138257052660552750128909471056530124384366698421417817917683834068104389417675095971551309989118562858970556457299542372309730706521526619411940169050452978420351160246330740474847572009410197508964175702070869121194903242768873339458759651102054856383464489942735336891313978014301802474019660408314338648301750186054035584872628641107385591342036395891898427055435507099661136422092882093629752140769419869220126436074116601282481757283660257496201966369808286744192244791080121886684371160105864153932786836685790772772457119593991319193338011712923304409582719895173629135263552767156813992067381180723400323393697469110069227946406354024768997272401308087252523070168500885646488187004580985321395866698688356190564013606598544509186173820351849693316383769129828407780939735919918159222569497764863852)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37783417958417406110247,631625224633317973171051494762553293810218,4090301396164705704361229625900,43388633691966086916653,9545873316362451388673339355628994066062158537,3525939764424463909994164792023,309518217798195482165291753,3060269989382216441923482331884,730410298419035097070354095538281386029385232278760180,1377609918271066835673848308998547958016759,757357465608142285076193636483904212345801316506151672,340889143094016,301053965957243000759528194,301053965956981317797849861,199392394223866909443739427448916683526,4209136384905228830890930613004,51428221703611727485172468053091975266041463632237805066922776,745373882263694511579742489241248692763162374561770461,22717259502746495952166607808375775,170161386968984070964973536859864050666,500504144766534733341010923,25195832651493981820110982932427983784886419438681546406863806203790317084661870930943]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 92522229300206381917647568768371312038895387102730707676709857312564680179184625870695997693879640457623460037324675554660900589522690723521620817080576732031673220392654663757456621506087573219196459234367942823610037790711155704008709614051054942459837981682394477584348584069967073764807929378989792381426127287613431351305241456722674876048859526153731772794043259452243102530553777566688148862628056807472356139307003838495793378121444674245347923792943784932089431655306633858760344662947619733478233198687741978513985598504063083928988251028019983061699527882995518945151945774279652421877258786262327628669750506477701663894419520313587624742290772376419353693609922523727107472142638769014656401505922759577574296492391230835577367671677321933192721305758743167715758388042294083381239834811231326817826188116304992767089031196182938496753686554184485886794320991957536823681950764906021997621152584168483480750677896451206803695123550831787658194930080892053852024878857087632658026480618043022141266522582433876444965665572578537794301213354939468766520993184327100799711179702856789524413810482310659763659616256111115002000528053400348434493767862307888648942474092798933505988446672978857679130866377249305955847684235145287481814050248120465999528848614332215721809192028595959043502349713020854442955240778310321194563650013200619371221409498707684549613245086190573891132053218233048165927032101597790324711622870260503897661462530200637093797744629468755843958446190172985462332773839872263976563275732010302261132559375304032128651783465385320716268544821853505279461738239542913017211465311946483900579194609555054523283801368759953417562377895927842428440332240461038836536467540932802972418539026561538671463082404226913464246761910951871629290777200035699826030567852113578914623233193215695965310386654607512657891898901421753646120698380482611975888236825776951938614288144104052165291429832362127221750051416246749516575046396236990052959951786109510992229295553849198783675676317719853157800770695489842747695290469560184180863350603925709558575620121899073102837586692140394361425342736922364568026876344855069165082270145748661629159727465093519252632361462305598343779621859067103729541086341924327836296643319140724411300333911949707192194902713935388063041428930968144930098863900657077271499528741916132793713782283678223977913736798177453380378552302796787789356364684783966190245868728328574749852464380963354781875176893297772037157028009684397840090035433700439239774508057080405110546150119246069686749275318163106671634044195931634734590319653118163399498514043941087328719547242547326858163994769188771250259439664211628288917540798233873193747048472796996483014648254429416795009885564295877599576823095637838456383208441078403667612986444927447893225538673042739618410860514820903750101093256272381)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [82955774981,309521760131528175302454284,149555432169250034369896865296844762276,4129908215306495922510158769375,261151591625702691852004577,897993744221372576294956446022532201760038465638378780,162183666145628867976690208371950890324,2535573240645683371664068324765,1165260427086154126882762922933158085307843,1165267737840130943920063893871989627203030,311025271350167181547007678549405364488683689247629772578367909354,5247830504061635803738020025129619873631611458061485649396,315557531405380537868234231,89161413381230536241354800620686036969160089939455]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1261987905660493364202637162284675514965947112187038798519660303814985880807905056135180352551805340329319371191413572594613430245301756933919098768675024874972591849424829453017511411259090184843200650442487612734179350822857550467056554144843171642947222963452821010372020661051919341303475156440095005096585271898446379481175629860297643535565265342503414167239237225715081982137469296419379565503848314600823472475344054385842515425438504252311443452540581770354800396025338768528431357443287485006593073225073877485426892326133296584600516242771811235502965338044102348735079544948113019051864906955494520900053411445314359956139476076774701522798392197238476117881110690055885050949231841881980467703102735596897900151467680447671715348298150310387994932310653484849614527343965353543613284736848479907024746791883618488751876386842340091206414392402424534653601892003195628491372122485742522479924106599726868030543792343153017472928584080977726709310289853341271214087258031997722605975024086622081397359774520794524062896809613003090113281198725859011546170980327994995425581423019447881803637489700997687365463283066691534247670201542344230068660864726715606005638768604053526948853256802719584009799200818084137922027379118403614819979182733807821390872730625840091807478414222767069563669537136932855115966474459412148605596059613805069385841457026825021525982519754037407217274921548376103288390501075848670887490453824372306541287160163636415708385453992247196734538231363346867976465131762093019662955477263781596288591594533384993237717277003803672220940741825263786586718789186877551532182122445604641078900899277121921201300939900399551608225757976952068410664784012841749592108030737022997730594100455335860025352623971645897168359671214439581648849113109949280269610322915660020782122856055452223395795297946620108962916572574451807536850067876415220956224721416913334855016520332341825195467450669329696819948510355914258315403699451047436299175576350463293698767628084797884486930301829661288168187816919463411128527188630106285843911730369033322426885125804911840232541394871590497810634974770907015816133539120943539657649985801275985525485276342984931095137911535885475934044291196438311962924808007914609230416522351154833281321834520690272187181635907699835238812687026629557399607297428960239176088760028775143260470504988193320345283095040309125955375212634458472279949209365984671082408943863532038254564798041811035724295921117414720215932216073634506613680360403170716963415457774656969224883053912745679663180642727306016219347130955817231534734523733020139581681941436291738016365349264348107398524173288293777523886595835192738122168252996007802349449537288062391281243454090041431879656092485797578953522105721298665450178033718724520180233092541126109690740173413802157975416660773319272137582027274698064103300031724166136660422542237407909)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [455773889440793453876882960,3387117599499919468162947165763,24015403015424706445376282373140039,658865095005653253226147265223776149843636,19797810808792586422896233227103991,302264220284761710151937784,28558900489821163132080308454698745,297423793991231607647448826,114095992571,85080409585204574687299987454724550396,3765460127175421693,2535602259293131164398385934079,490423798214403,2783029452564056233216267923204,142242730833429937342141832675551522566,92082581255,4017692511425801992,3333066190876323593,468448596143882,3050424501787640197535750565644,307102580020439041144139534,27586246187015568027596031718469394,30506011840789485118556269551824660,2505851794499436246880338620184,3060342529211794655077980974873,696975387951878086046353748768245974445850,4558058480440520475,225978171321864623303853025025028173597,4558194842168143647,25962752021863400093065536457977632,112484986657,227318515187375525591787542843413442344,25962752021863400093065538874388265,4558058486882971434,28884260968450084602456356032753456,92449479773107897746454744417390882656644651986895,50825521773491640823854017668202378941773821880348152932773847,27941639614921650142860684482169822480605741489633185484927494976619589603,409779651778352123086783327992881301812436075502669740580579225589,5608085269442265491145125407089283182437471836163359307948856471203839]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8347624398809560598341432701491910438831529886951349957441696556348982242469938585241084795205258290302437226121983727225423976519484983493211381492868398210937837557388529250420312915054673860513461897841229800972530942900040064031944180830919578709629336028363228707855685732028379755012756899386346883237288782509383790132390719391729371018199820876673083382050938713789588253688945614336906614020761697993010181023184652975986277716370282978033643672258931658673410405067903756263872161322220413033791687307617502144351829141074430306952615880600356003360759287666153159034239553701579815388612295318025883367684882589891454402233946222798570316564038625652900917357381060512819650866785906013987848962961553090721194824744814757390846190663988568500500261415006167643828473601814881809440927997308123316349882193617574508796271199171820423180354602559291837600334143784678771045492075719202837671007405286597325342340785445722303801271101834514697783710599677327289710605779078533096555358505510777750815811386726443429687965744926753797364236223979877696141112833607522390021002357326989618262306074852962730168990866264759802688771282681326740866326968267915075338515708200761502811331522820884201937419871783686721512762186681085571461366105681218154114242215954367159755862787991818580459997059374669920395715986770703367438026087997975626134275915076025688942201330855336128686270269727519336849031528665758261918606267225376537408210375320706535762768916357418545439510582233052692589450906541590450643396577408305797750848895731829667685911848834998682815420022764886713932765622362189508522374116678141403287462964312427329291403529310224104213562612282068616010461947209849160621251583040024039782838488817806620115853050768250455201048268178060611669517271669353160939130982684383921482044971934053906216620512314857842348662849614054466108174370597500188531266667281204029378929066398722006754943339466877867858327106690353157631389710828949633795527790011024752596594479994293400300451639254062827521906254279896758843971398188012497369901557586229225907609792599209781640395396396724473519376135439979678448079815203999122789827111376743935034895703781955630023809518245666535135515608579948981698598612711900326709156371466097649191464720356723843910836508768954346815156140762122898991453532200797067031215216916079903716391453618918486487358152725290612627665982943422394907801956223186663486173597460256011813014551466425312634505132478944924958842660978748040274161033389459610523519327851009827648312642500500022997641822161628790674326246777261634423422553687713599392938388484258433857457559070013346724238455476155287082175778503783522225016774351543638920896147083776104391332360275277923580903946373996737689505335885429905802144157285033829655761902506460087130937697319958240534249611151911604522312735074264442831432682227812203420800120675482259634507065688412553231858146020)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3675036259765891150,1053683135430959484531121416466971196999480491581026388,3525939781690832535776471953501,1377604600386439230237254828542205541921042,1361291651349899485141835876706078442697077,68702732104645596253887412567506047972947137724547462239728038,1377604599412239836814768791605902411477493,2476177510334664025955381096950,1393458943275915393967061000328797851530687896273670463219303539070702083162181599370848973311]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 885249740233133483088398370811287439955651438069166308342219124815287290321718108116808319040709658174016206344374015705983619596926530387842823025193482206089538402459971916135327108681141783811927260511853371668007163849765095629440857960791940745416024196452413460904102909572090053757785744715417792246827323509389513559884279672224385671699177834290029642076013256260958883875060014452585378938426226627984057899963099195945039345647590876706757026768358893465116382353404180364451176225700600722778069899054686512162922664361626417283327559444313130149587649946950461921267243342048812322692076910699077931210087113232790080654656584089267763305682421037641043735812286881110220746231127525903800194437656588470659023810423632663526772071443686247575238643150285298218118175369252358145853526368260766573749702088475503777294137799724427174674737320430806721803958222912626751658973527958386430554620129038511475266421209646663893942127196990822704728736361475148656247971200738684039249221293565120690326164806896969134174744396630101384053516519959961710904309479364430986121080269981029641849575423570782824352315629754907045255540368086563191152732398377224106564328325729716386149804594073224665790246268084555106769028104555802550241807572994783151584830622137332239770431526862149140910586604455486080796105476195850155410699006736413280006582020262131817593286726221717964038628337070161071108376313831130976294657438268487179800313212446325159453235305061773812046224098671053015130979424911261312955981730567414484346667769083592442475630728487551696874464426676675834864201601472606847959217838393000523791367571260064072197637829070910017602208268902154012575700378437083514096975784521057878985649037218940610554069687172458865272926946936779109735381610828509686525136028577621675852350826317871683290732026645218843370625126936535281691302971005498622197709996955699750091327491705917981133053327073903546879226694717158401546333052028171449712694301691490396704195523697351714164553134985950723525261315900711527387250566331807249245586521641379739630208288504658947440525557685551173649698715136782495494632268027215389691836160613606611082213574219470409157470526777002644299261331230535421497054527436897413770142861371555287321003419212674459810516999386368293308508703718242251448206689045230249142293351185596615052914286143128224329351861049620432614711288876610685846269500324663495278922808723113009387129652549349686391798307304373278462783077403839057475010517280642211843494250969160607031574828511337890127761151346402521944264760047108814210982487440076343586485676292119741459619775698719509436108805276300504284311075420832190546834046561294847376420831469294139981609224123108388965900101189298557420)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [168164623951689430252674149081490567949,114094813966,3060299007143878265346250650383,499231972635409,28883349741809341813653422245819154,3837530919917466387,2416724952245224838518154736404,3397013861535927422446241198869,14020660530683201467161,37340155633507913839388,9817647000872500141910957034058531,85080409565408419114107496308547793701,4630261235785151270,112485380903,3333035376366007081,130084529684044083518164151217206468722418164839215,4630261235784364848,302264220284761723036840753,57997752392816078762802,3723869935315049428411557360435,424454709588788,3621331758381478709,3367337155829698741366789124918,27585225980556892089276745263133495,3060299011276903786747347481400,27747505070471805856702433655042873,115707392826,3060328028448341885991945122620,309521760131525981647942462,111411966783,4233834503991014208,22717170371062191395060335170433858,302263924956589384564290371,302263924956459640847971140,4486062474621891397,24989077542822864908524257444410185,4485992093530993482,297423793991231611942417227,308311062974120311470764878,2535607095586705483858306315087,3495204576242578257,4522141853205541714,261155133526665655663473491,3477198968454853460,205373595795310695959771766013528159077,277818063068333778743005314008912376681,301056916859651531376604011,696978715322273213097510593123601095471981,2436492093598800619552056554352,27585275496949537648837711522050929,3367319021352090692770685662067,5709649634588562466685457512686467351556273012,3405066598231126901,8361861422638002727684737270111483846790378258235522757526,127329805872425256096543869950933467894567037416284254746676853199344200886481822264472504,4025167390546964185088447771833133173094384584093212476826941529437749243638967869995299082276149058274278763050369168383]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3040236981130591341187099586206367075047219931587710257229697672448071844319594456176206163206871993158197839118343923898523663705385681993248958055474654358823410881127055010588225279975948940229122226602921566202178054448290565014018968947215015159377732701207713292721298023830061551567023784449144763524918688293302821837062746714683342012397750634150289875734373901771307015579981706379572352148247813357025991887988209298475115481367570460247765598454531575276758927748357369769494782147204352602966551979693090853873794827620343319765251145506689678323575227060021882632921442331756214161902920024708946022596251568761496366778058011737175040808473121439604106411293724254567263709854214893537032513822462763871417626701388792121439784620609692839406700703557454103279471351633756297368959920738507062321763487924661356253951827812937742816762145783088301316675818728799076178656851431565763172946499411865011419214155733236859108515035478247900033280045485411073052235698583257678826505676892307347657899521654533649741463633571674508039655046136974141271341304785961529949556306762984106924143426935226274355161989907958112394549523057198697286974568768190775801018122451369776759025941723595583230969690445701284554034243227443133765807867362298074447369024390460880635890199604365321380093525859313902811533564495455515042326156413249567081171587992849518793677756431380319090007514665744236186023977559272732989286761462467794589379364763944888640141809632851245292526353085793331386211396091715873611221637351269768687771561214162435556709250089882948133140661030580717484404240952786262413076333237331975100860972738167912720443207163096114599700126873667631590037605641274771844414612071663361413519951251969089564650311329537392032155786029684274626863903501563287529703667164108922805903522599243593822701843973343590037150198360196903039950377770285072933204886224306457137008407420986854659357289380952845528044972196203302823742509413490067341162100792474046305624518512167322104620486184357036763787623199358254283884328708067130794180945059322924378350316316036469892440549360389415414128522257154943599137834556464222205974885941274672052948107679592172886727824809439740954415037663291706413569833442530798566320889851761038215753899357623836611603750362526603931522674907162022687918975779174933389802696894720720332252062567329823865902084106582541895327275733694930928994785361875418569492042628704051752453600395633877876930449596166824090775391171878804605487113766028500924164712738464301550521628789306079151241189309936611996575709701239708278961800564291317062762255977643043170184014373785436137601078954849093231314387701902130148884865725919333376538512299329535662944476691796379563603171872836977184171507820447839407077695906543556488810242432230644828333602738370746787547940849881125208700543680335384002330621417993255857213247469639677549095693738465705273079241120)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421294366441468996640088395589648171306123545309897894005146596380,334736356705564004332527771941792882168304776018369818909781245247668917253172,18377191632231987067590316442719998492661134392,6204107702560332852447087655236978804206778434837417702462,33913100087572523981766689873867839,673538884848700390495872496288537375836680875103892554,82219102110823572818056502130763388183130307736717,1225160094821487436451565412887427771348123,1198439609895757129959416149150,631625222361400860412625312357990850507935,631635857564570992787922419908449389163682,551988125054115,551988126102693,552017922438310,2720490848776893609,290177175949866128477959340,4269872095491929261,4630221636186813614,297422908439403290253014191,229723062540984056469468336,297423793991205219368383665,261155133526670053709984946,261155133346521670568654003,261155133526670056931210420,261151591571659518334743733,309521907705524752689804470,309517479838120816289789113,223660869926533203548222654,3332804476238836929,3332927624226026691,3332927624226485446,3332782482248185032,3332804476239361225,3332927621541672140,3332927621541147854,3332927617783051473,3332927624225502420,543220755543253,309521317409705596817257686,37783111678449780798679,297431763849446150641562840,309521317409705588227323097,280502669871779273676960986,4215815705018676443,3909388385118860510,3909388382434505952,3909388385120433379,3909388381899207910,3909388385120826601,3909388381897635051,3909335605878338798,3909335602118276337,3909335605877945588,3909313611885720823,3909313615108519162,3909388382436078845,3909388378676409600,3909335605876372739,3909335605339501830,3909388385120892169,32025277278949947913483,3909388382436472078,32025277210772709750031,2468130936211649810,4341929662417745172,4197862859295962390,3909335605341074711,3909309213839209754,2416724952242900697401803420957,2535567196015630295672784434464,3549021244724884771,4341982445418329381,3765220415117735208,3765328172625966378,3585294136009569579,21253189493394981172525,4017670506696160558,4630190855229027631,35421513947490841572657,3765328172626097458,297427631382417280946877747,280502669871783687829599540,297428514592096689406620984,297428516934219210062247225,297428516934245598341313850,268413411711666180753929531,302259497161586142177211708,309513052187373504032683325,180151495297745374243894592,2416720102963413102176917796163,262351219097215336421569864,37487801487528225912139,295010370147111172987041100,285338963446048150155310413,261158675986180504375539022,2684468656880760144,2684330103383274834,2684437870555182420,253892723018692059491644758,1676993925734161840443481894517792417166679,265987294922175630145369432,280497946928769681029608793,4143749314888054106,302263924956694953518249307,285338963446061359327229276,4143678937552434525,180151495297674999057134944,37487801487529836655971,543190959207781,543181831353703,560817237669224,543220756657513,543190958159211,538792912631149,538793986372975,4630239228372858224,538793987552626,2720363305428071797,2720490857366828408,490422724474233,354083282630010,393640733783420,393664624539005,4629973128035972478,4630261201156978047,4630230414831400321,4629973121592472964,4629973128034923911,4630230414830613897,4630261201156191626,4630186451814725003,37928739796697901479308,309521317409670403855234445,4197618754828645776,4197862859294913938,4197814485347743123,4341982445417280917,4594162027876660631,4594162027876529561,4594162040761759131,4269929250500785565,4233830075610838430,4197722126369961375,3008763006370985377,3188915809838970274,3981454775251973541,3981454775249941928,3981454775251776939,3981454773641164206,3981454772030289329,3981393199379133876,3981454773640902071,3981454775251514810,3981454772028716477,3981454773639329216,309502720425236019299497413,261142145667614917404669384,261158971133843769156974027,295009779743183624014017996,32470161110855148254671,295010370147111160102139344,309517775202462693835421137,309517479982482315373721042,268414002115584923433711059,4143749314887595476,3404994014357566935,3404994014356583898,3404994012745971165,354068514878943,354068514747873,354068516058594,354050261136868,354059924813286,490425408828903,2612389060799116777,2612389069389051371,2179035627817282466891573245423,4450046867449525744,4017674914942891505,4197792495115187698,3585298547746289139,4017421998009038326,4017527552736048633,4017527551125304827,4017527552735917566,490433461892607]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1488337660673530593174405285358943823818823307299571682841187631266448212497346599215086284836377278225600420385788638252585511786871897859482205461228838958877340790777444874215773109157119088230602795402933040552574187446000235580307797720974912246518561620431372240143662986705191450889907802389814316042168114285489286085436391825197068425196021692879260170766723298664787338406297748298760380316617993841045981421423598929793145047237810411424306760963956385948498146123320577895376013580841125175330756340328392340203176820125368907711216512190088667291477386147082895270379559046023216362168728487084466387791738234126175095510413762618843521030415278971924013342506135695157245071439944174907802171007661495355733758960536045152065322141136206724556097648201250161298900264520810005021655527971850759668227957833930011307623855811107269348954108851890598739742697121566608482654146017023171980628378797919538925359284807907977377109335054709735291370772377080323231522959901033093104553825450921423509663081784668204869153766680788213997766167782982397142371229314560391716354077421070320695702679609861977073634225952400949525871039856786016341924636839577832995615176973247453397319052709986615491930249687048320489049140376044621224518736596785684002041158040604757275829595128687760499546602865609130468012106922247180301048400000013288083167436109841777266150391044153912608020928147393164115388445390389644421734511529673189986153158535547879173993312010020245643185930067766294798417380468347316591314490228481494558812106896352522659473333927948675050980210277895820789639116424114646122815267767719979151397588414058364435109920047650681459458059456731970818834377857172278013226793442628358482324768422820866020727623900192754492258302945740104252741601480707857280468039562796832178103247860632672657770616083269031654168956968568078933463404103827578099201583851546198222366706255018305735636313279191137817534420684709645517130787151372420616429396426671078310919066993266567725812546601578208473002901717676249424351956454072369275806550478529312750502321016292051355377240631738905508158944121233261762254788126089067512904151851239424104277387683807843981909980091761249355789608222191577901584981376909759461126177740374111074196789636368776768366675887535096532470682171117474573064411998064039150921449354948649794900092614304822384436267462292699461138811849676112218712575753108150033022385854634039308701351943790655408081094270481320040388167175890325653160298494970773210308020948696389178945325596190213796335166444900051421935609501266683311923086628935792257102556861689948127946096040134577908357261152848822359671841414994390110219581965304887211001073721918661242683095005847474420033250884827351286598816661002191544688052173977541024991774082308596585070086064260222371914638567779209302916944320431689467486416596359750101942915552316750093475479701022710245570218092203425841352225259381648392048904497568141466937288684106839084352751907759042393984479065443510351826956213546591118714361324088852528104448372953526927644750240670389874610886202997438651804237207027772493829960981413722240243978833669786002247975085152961951627026858079428583767798152342066171330805999620529883402297568126896026149234617823962588614996997382132385166990743654998830810923016967348486673113769557144203825642264328280089071274101330069249557330222213678469379532192319587202071349499766523795130182918811677011646067351945798490313817981981)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3441066791841510913,261151591535423987359954439,3332804472480740874,464018068878860,464018068944398,2792555049549379088,464016995137042,4197788097068676627,3549128999011890710,464046254667287,2612397881858340376,309517478973429688373098014,149920969902723888268981793,297427630913880183925650980,78926619528844083715015800183775258146947270587941,17525824338742403137670774732371497,2139310309003118254040625886764,2139353836087882386913431926320,17525586576875933143062744788809267,297429992673582371052729910,3495186971437512247,551988125054520,15334729818993981697641344258979386,297429992097121618748257853,309508623383326412218054210,2179028366293011051304884844102,19797810808790077053146670182446664,551988125054537,3404994014356584012,2535567178305548998220978599503,295010370147078157573043793,309521021757150925104625236,309521021757150927789962839,309512165590534127604741725,2535598632218290346207700858465,2436561002369383513182115214949,2535603467923658562919410841192,27586166844002296904693072131667561,31878640163052554172012,3404994012745971311,308311061802909498501117554,3495186971437643379,281697426664160543833863797,15334729818993538975783576841664119,3404994012745971320,499231700072057,309521021180690181393102460,130084529684040752577520257233540618559772505028222,2139316357616785062915526637185,11151701217827911079054630629901159480139495050,2476175091302162770863695345293,2436488465935195234675234453137,4634637711057850239020907682774229120998359855797430433570,13738288138593980550154534677037399709657478950,24988928990018150662886869355509544,2535567187750768374711600232238,5296894309899701646754027943885767452840089186427575482190,3404994014357567313,3723878398533872666545202411346,32910720998893570078547,17858051731749663422292,2535567187750786389109841246039,28042366006442390665049,28189219284110676768603,85080409288095339662013562504493021023,23041778062451322736520375950686049,10385792149422011077337120007927651,3733767402735228284338795329382,18300899646328599656295,228505281257153612095567720,3733767402735228284338795853673,1584742185475202493830461667180,613535541901165,229723062540948864044316526,1822441188097977388658890389359,92083500912,309521021757150925105149810,4143749315692902259,19960307793079966421883437695448949,3367337155682106769965524498297,249905248999747462091212986559145228157,27586226269962689786492989234657151,37487999839433660839809,22717259502745167768594296716539779,22718745070691584386488228943378309,3367337155829680722567013480327,27586166850049729907865421857044364,17526071955766693655895286481696653,22717170354137377494408116400961422,268413411711419864377472912,2535567196015630295673858176915,658573105941304506569111028567737217297511001524713368,146232605608267497017718431523384604570,696978715322273223973710376501422668953500,3723878398533872664338930382750,109798602655,18094048763823268047074978915694501,149920970028824677835388843,265981981214919730400180141,32765309020433084528559,295010370147080357133563824,265986408937913774173271987,2416720106505278036321432647604,295005055827295342827354037,93911426989734151752503047572870417953690615429069,664559416647670308181519010712497051993329108387510225,20284757003960829845342695090206675,20609364706227930776743329508112340,892811495356373,17931522004889184480680407081596900,4634637709230304120994679211978839121139765089384023078889,11419010637947120262025957169888171825960859644,748376538983364291960721513287812126418771090079135743]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 786876406728066325472680566577272486213399669079271480687727920453037104956297397674563783028021099736787504179579417781958665154802801717390328155790112455844214453276371015691239439396713991742131065389914386555708568799787590005116789468671412781944345097477733716923643224299053769229341259910498830187634566270805340302392819092161214433455923190821796403857108507699418796016361369290455609747621871277933335185992639783949602964635577434690651973080907943817157501802518741335584360694905056008866895921357078222072114646641143914016374309735045186130888724718251317502942408987479911906064957275063811339060155765740287964915669678422828793651190302929839220376508240566134172037876581173284590668056294426986732370331282153539239720388462628902352468962526786549008771582994296170924419676959130507311798876811819742504232770799733785527370364904146206827245157364082289530813365912780165015843357488534380920843098462055388246886942258469715713438735208007539604996047009478281900904116730693856578265126488255546092473189312766437148184052487404077460432561239317706745948256098269781450895614316038336175694260320920547841858738109140504607609374528936995190112643423259117639698421064823998780837099187466150097398371361458596537263742826272503450552205965025774685588521041332471660113067870738940341052917330365427726572043361448551116730583426680503812808543269391297061921587913825340987333694968940691496346795639086354504593030495764775927650081237227625613660165302025883601108261243616078498351368359644540396383308216771137563139361443446649138976891649606553043407132890586431982440266401512455332694197319168929328121271807297030023167732088376822352519855564020634676181540701680480395869144853958005441096575351377662487972926918928867501037134407028434972340270740983107057428039427661673900564145487037434377405434677169851059995845332452891416041585187377302656620085446279988193338149255351196776719381983542649113160564795660621917612850324075828576249965559618634347535658590644297204230464958513072328273299142640552788522840842565667320419234144348336772962431124530940573477225995960245588725927577148226550983776778887572040076025164975437628573694939027170511563956842755431032700908266023124037300635872208677012364166122013492580408744018215090455644056219478258794329585564045879739397212455701594022819462615426727932987845699813161293523892989996507203114098559324766350630541294109768709132770785862312341357920724725822519803488917086893415904604047424348035706022590217120651437810350480192460492804421004568822293199160119363976527220419122061935236546240172445135998590062500804630052542637245427027749805141957319521883796388699523758429710783376203701571245201379605648690484661049371859376545111977057053812436695177480507222854466721278300604515709377670126853663039117128994199885015905043331105193919105995436209132790873579903884696024514860152101828372426935380341425496336068395752970922867698206474812439881907319548418770698347057672420090283703230885970706136268661881798934136423992211721304154542305919319714097945933920224505742531697216146299969668812048686598595153311715072851648991533466183865989648310626608469323839170675807119531684659537874266619769518970752210430)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [170156518190288227041802730943628621989,146895028264052199265986107388722591910,631631206402687914492408432721289093462465,125622106677209580465579849682959219141,769309987269805666550296334499359398170847733957310975]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2110937298965385811759946132321091041333003110393624904305358538553232732211940786602360622277340960070560345450467871473559244021670644376553975181549192072705188124792428812030627415308185142683753545139854522234513351208333133361833896630335027661221221227403412668629060897673114335563395238150735930305868207714204952942107891932645284461540359150426583291407634565629055528012669538319861164749314337785065084501944447517315805358550230258552979164924718766821136446131901197787046866109529398973045510289847528477875141282027590850844874273246486902239055288925096642866690472513739349114873901840032186159891547744215884549688678569917479810178765313817112983475759692429104019223966783489883836752110011393778243472368913924454393728210735289481963923185084619890570797701520617930534644719614677400581584739533461530242563171183790763518508128162833154223970999595230677624405739717338568404163923318290817900427296807041018550585986555223735851271638789630341719066732302014507171165564178816174069788557114955953252862532238022897856889180610423774899510186641542469795111422681259987785102566257813274443613292666605489154607353663796445712376826501525933770546211515637497115064122476385053773451094353863429568172982493287544289444918898093359385877504772669171946006334574511872994314495608614965395319558387319414924542629874951031864705958478170399547590456643716290071861290891628550502771592067553621529566555676024784795631352245657750503335265899071574642432492883808175370691277852662068594000803517808654536258178315422101102770139607955218250126938235968987293300802931478832990783911435233363275757638662472770971871890998146987049498340730073881015696738134235924122960001859429349012458472238088933980617549166348064959087052967463140065604714858754260224437351143287186390904443310450848377851472692948938475694209708803278508872530043357568007568276603174003893177063028280768603619133504364194539271169747716562616095647848904973440039621338132210457672938016771743503114944357517347654926075163499390785236944261818947713500648765410103116149285965389165023681127630342313893099617553758371451788208082068705840682293345905094156140913615640452614979231245589672043107322482463662319425203837917831947709951423231065133177819272682361469139443082241082257073508480204266057843514304256312986260313291503045908680840519741881904083008818634707829243942446724494002038247322112381100256586978875637546642231176475028533272618595455159408457784544426817941898520663426772297323742797829808629350167283105654296256035224320261707477636264810814601712159260016627941749881090224992851684350116291772058851108133122679522532338848920461622824574032373401648372094218411394032885170563715058613935254128982267160483872879654634753806582164)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [15334729818995310115427227744516649,696978715159825769382768609779421071456810,2476148492572767922982004537901,372361697398332771928029786,297422907826676220648241808,7870436635252478714233146145651382,3783299521304672368298976590587,10223443762676832205735637024914174,1247978974936118802029176044289,80426164161805950754361637457382783772,226643759073511432396268382818698672932,411049094909814719541852994,125622106677196282281564088762037451587,80427705783405450755916470815047334728,80427705783405450165602641656563776333,103975590020780489202744143,31479577376265694372441257471916881,222460652141129844488420178,1029096297899591944450573069199404032113618,1242249362158620301087137270684988827209936642113158105,20872606593347230720424028729841691338008761368477036780370630189158906854,1128510921842445322150570726809426940041349713850153964,20040209228123913803565399005608942,51428000973360332685903810561215579351382588020857484803488767]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 185192641379612771630811497101630913733482125666659781742829375470917185438194071864272188283483635835424633772488838407718124649964151291896735853296638640514993666719563719463820307961645480120328117049942412712874700981426815124786047887107946279601808383393784945769104654066262015924199021372525384116149082463064483634897765558396200602277880199512224785276338806084292679436795394754441230170487010941471187462735555840317252864520194210306965666304558585890806660697333119995537524224683437750748580810564878519677350846499746218715823276833890385343614568771082971120221481712593331188805618596245240104873879891519031763787027659120492603934590997408938704430048983320617835722688225360011036418680890384173254279226651112806577657304262303636761043728414519321575244614278697125274596896809446689759161623041290794220598782024011195061171950756977735666612136098717756626412237841638209710488081173099108571947443318554454183880908332537308051891539689050937940448584065273747658444955566592995894689800658784452784887705776377610665903426486689718022058650449557754065978226128328295215961680588479718645771317919542317268377629750088898033411875856510233708248543947878399647774871494704698991095969760161127176567230930419636819118167567091852944957031103334100250272239694446664186057507483083843136647766493824568917883454124169087385041310033857448911081391888359385885502081412018916559336278408191178597831114733492148028234879555702787311292265864286704826005959350440711707154637473541153047269522658930184042843618971579025858816141355956113088471690136366108228128820060626511888873941877150955387634463066069132221930555071005622310005592036009418237409185661489487231847897817900996313425850625835675331049477368807361529769523001746692714012151257411225073387008234608578768818489678906351085870929759706484217879257462910222186299045260986530877783726327706073473564944204517465519459172095913848054225755624306299580952828590380764714473278539390610659760894576283497705424571320768047037634519153251771952467505053483755898492494470995326396895876008478637194115167627752752028667688690635378334270668711056594466185779006197188249990452655626092022971514146136466479451693980380083142045530412801256480725525977664425382847736234985460217016310911093779142030510921276230105050902273142504468918415971590234970067372210152762833651967122024608813065627835811997949758286679138949144640302266937552382230272410180140005671969123848829782593302631453229402314004219066256122672708557275262162794845580094622210305030423305409498050475910392909037029471849647146592135928706896054649163267514947860223846751831777944103992580926778282335343435552262672201942264406097678368404755373579858056370827165589752863440174837869425092780611729461464763587528388005166083795819501941439313714275185777425797392248971028270395954270809875187946492208936471829776857586371581457)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [15334729818993686801948741303975004,19797949462913132638095028219296867,125622106677197491797931726326315007079,152341183373805277363190888,3525939776378170249145996164201,1065656853014814637459231733226056537098261812856634481,297431761831516819572931698,31879504854181009308891,565760442856766716274848737761725068075002938146962690,85080409585220290722954977637754518978,23303078444918720134295716581182692957673228908402626797911502,125622106677180564179819719131768208882,3990476947665978214547489914790949425123267779711306514021275700182527]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 88730754624568303688606884374662504623208172986176543053450290284025236272000895763461867054036872399334242185151288730790426828479202727796260906910349116338185965187054388082233879279428286539803168285304608714316491204776895235795952584605250897036154586916045520118196065595197776046207560977638905445429086721848260682392426640996032214325765690516178508414186117061696428406147341081094999209923063070674390812424633342427355242619382220555099620500421581132559490030053556324025978394667305086634661826417584823720981706080012980968860262040025372530077815779064375567319822345712666509930068302505819619111542597953507084184430520494456301319459928308667018806889323893162630478108178154795239662453328695326434843012285319294862126764552570382274227334492589523414558555030254685413602518675247385132203333896758422263951798695338842150742073075039782526911404214465575416509941406401734031949190045913122844459393396702007394945884676355028754153419008919194975613943875456435663063022297170102415626937318044928045024796491717260690626638989606798192633087129064142313766465698595900071111658016889593193078341670310525752773012299418341153152559204919503386111863454324188269987396724295495514120588511668664294830532713939297390131270077519261295782593598721861491131666806088184727961709587920224776887662282644649260174048995318624746395159942632927860640929682481897916387903970787521054576908875022289672019330973697901350541417509717346688072595640125773446795832450003579636043325037505424961979294971504185705886717583264385793560936544101119766939291283012531426460104055071830161113437137820385059017802547719837457973064555311598727267221973468664153960289048509692659570344879772900228770014276325167081856860784853586970761033059021979392810885707552288167696291860739472594738651170235543733318842757032353163741333619919236400381094863285730967526715518866934851539338597176849870082954371946446543341275286329609022667286219497262391778164366226573319344348060927539374491345795441018831906632818455234316901440400424930276732723583397454960629678550676453935441795207473487129053492633421609886484384060199053052516155656704601763156090993471008587148751664286157384747238093419261809088651892638059425872599329413127514896835676843128058624062021291890412708221770224808288694895197085307635627432720603924371006916047744771135286190877188109820515355378400776976903824651674845934767279369993091017570213488770170925237518352534596162783176135922715801838749341037586062947235961083295216168964205703599984799835046367997611687875029315099422522769404271364546345381136241282989488864759137867421503163604838363797887765942852650268505849825467968355633505413366276867204565067935724840567921260889070059416031322916011207314762311743828004259368689544199849601522657702136819512607892968322730588138120468032)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3060331656406446400389478760023,3733767402735174234542439022222,1871915261107393565472717192850,11775822561122068343257289826063039125254356627,21252378744308864073368,37782246776188785278617,32762966897912428904090,31878207808685253279387,27155841325824199048860,302266286319908840495136413,261148048643691121528815262,309521315175594685394337439,222464489568375107572481696,309521022117447701052669601,411049685205625083615919778,3723878398533602470356085128867,2812717046425161880693453143716,1328618562599508286771493576978727149289127,2139353834317121105013714632377,114094948027,18301332060061741891264,21843178979816605630146,3367319022680220230683684945606,83750451303830476575776355131068661448,1938332112757547313700140915405243407285966,2139353837858391500227418537680,2535596196067048590888668544768,22717170354137377278219939782115074,8729471780735156339643094868720084459423443414892924780296,371195479491594217751220980434617873178873221752995593,631628547621930176396239795183538812894987,2476175089826243092169099001614,3367337157157936372267916508944,1938332112757547318536287510196679948254993,309508623383330812412182302,59622146906759185415973,24499870344023634624296,18301332060071407599402,137389584287770628294349691372161974983003181858605,2416724952245134482804092714798,297427630193229467627568943,22717259485820206041781312068140852,9902559964447037888389437003044543102299422527,28884498550165208350691999029018435,4149705589251358020886765911884,565760808232176049002525598083752869106569147698790236,69061483602103676770939356878301836417041366302560,152341183373805280584810337,24989077512599129068293972283932519,1029098958221723645680820347189454575550429,69061483602103676770939362922930898443793739857888,1676988607118099727447383762904838782336993,5394950055521597296412581094459044407013806240867984130031,565753135348585506280075763745333746675166485416656892,2416681417337203448442641989631]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 188762308163235062099262714033912501031092365971047255403712944042043382980333457837433765263272199052194389138338987961860154417116189033973793233477093164084758854723131295313064654091387288911469310825313587432491471737672009965427790991147642311032684738656157319912088163013383814456909960150916603754571811197497970922205366487490671667167946615634903650037347684838758323336370394750606368159894763324884736954401716107731766873619462161271868045602394209008753447883484038668366581716386698707937118745353178220671683258223055994631832236623416270184787024651427716802097033936634662067433390588393623585929496915599139031857815061600617467714253959815224793020198537165470490752505945827166762459073103213676508732671833241203910432065640229044321037529979670590705797691678293874877749124942890783992170021628186711828669318664649531611870665737867101721935639612430897653604148393655429520190738126108803426014506327728232974247692053719132593136020940449357288525438391259746332322107741944555892770088139183090304708684295607378351764318014189998548130179152395798560302537451269529616141921335700248437736212507687058790616171066215728098978418356345650755944853194404427095767732317039803518106569105226302462454600926277235386681288837580699734159132203007074907439246729792572093688509883623036846327350468128164389478625325123432337986179080285091412823282789649861821220942073200076104350989391786231877699423630728738052584841647579063653343397702195640740888201212938179768669246893554857972081174726235065630127635109822946058268273864649425883913042177523798545159184526306071086807425926572451503040896900717030484397174513988019965807305015144591032627838281794454481528122710871647513567582986979515729465725490198115433859839846583751234279333306970813972244460184268262784393433520324588113995218982267723261690628410871951653869752657548889868140387416957915771336284501084839718655485630571820463828557603827845037852708936194258272323695153268645505697752464094013961109517164561153781854838293507460297057909523241817968217140536787848408454004672868439726051920398086860127302865477656688153136936261900080255823725558664784403169285165234388700356077620047247089742755568523365060963061412226240730769803266959992829498979751599707126414730986652102179300450723814144625812143464518185083865107160424428841790828821663551588115196268690092073118194903582595831177440474321581368862790903115788274796971316920677730602620546787828484391002897849797612519035633828757259452935277047698663319075497820093258775896564880004516933962413796875413929545082151218076399221643212610131555874575341891135289231776957437423270705738900494251445340653149470221968653456956356262529622295985544198741724580633263726041383597618458401984916310570538878575616359615610959542229632650381036886909649593418203407168811639882678238237319829149293631401507234999107116792569817308264135898904684251163254477200231352496382449408396523319123409783991507729244226516226744921166795997166062638634830547897035755977299861401)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [28883300209699627491289585444896806,60265645262375052950884381591662346551155464860826512737321038,15879306695586815352284446304988541769934323957,1393922866497201718997359781539946479501631,261149819711244188749939065,152877366264531839308251455026212815226,309521021180690181391139285,309505229632717432594645469,1871920100205395351108748493283,2545433226051638713033529147876,960746659576718593046038364645,91354736376425637061229204890063717541054516216297,2416720115654863070477519962602,7615107552931361423421916925494971301116207828630712315805953867666051945006995285013527594384256979702530559]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 361317433954967845757589068243661365549051299735449241589535133098780773807361635078460002574225854146979504895968191825773649539504453603495697710685771694129455325704126742926473589638858788720655495954427600140394693252197821136603137059566758400855914690091088171028760848350803251865155154231924926394961742005984599748707355097574628309982194100275506990290004800919530249747520400685507025902473678220282088224161019634915437812561559009424022732140942557596823468109445173108182052667498437405710641548728303115815558985806560954167549804476588269040314284789556786205676703553133015516490719331982118896686602873149795655709338827762294512018453432850910175166320776996161569095852385549602210453983868435376380894942137018217503327976183983310231576490986177217208779618000343998492709732899236661794374966047198588979208722462740758118010412794020544600426009568237973487100041814834600450262412976665782288775966546990350373778132858257771174574660385862746117822246833158498164449107743890703928530470273146982813520745786259687397312801940846225148342882874627410660981729760471268074859324560685529564487765684119110822146106410393976069533647352137321701616595829696455692798626437797967115525829228220378250015816079321235607289382730521395582260410622514956170060299639714372617455597297838222271175548417815187232491867493058170387967913252479197205375343387583472780348028578651686793325941994805280752803677903172088638781810624103797430152334494547492960828649853430468807095807035536113736745204022148232882999786921395422232018470489454693506127416898301263559352165536883989137750601549604025609631566855793410666281276572662735152898458674043161183969795079764175048487591433954440026568186122401638529115531423227435855293682661045394567931008083296038738334963840178389167795007187518938223266236342783752511391503829608550851841082752873421329415365487926136097757675036549275456929444225765443563681995940546735315401454944233402812005774793948735862759003197593688397460870719269239589336811202234819171995346139425145531782775842127772355093761988340448704706314287330132346309195565660945005191007574902195023175764429479749741619346693028739467564099051062960318584161511075716747718928862786276732106491202890236956858681918929499694489556376164965812416718770192835676486503404614873217149698079698371942908658197191681985657640052380541412720262417467160045258513541297729364550847362657136449642038402887934577209625472527990074006905846790351262511986161494876908052014202339950776253080956491664103219027723805612382965828078540911953054305387851422313332276257198741703028638558864801100172357417710965658170742885913383375266082075423984808518428144753296977164652102044648836396489829896604363068721825615485601909490998826736526974892368019426567506593816471205540167974)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [15334729841965638305655554049328002,9813356983651373883180654867007707290889110406,5397411971245466807933381788950883297177781131,15334729818993686549736164907303829,116064848631295333016191912,9817716320674421475730413329204140,565751672954809471095693799618264517160366653573841842,15334729818995457437167241024258997,22828998000022435410097446713289685936144248314679875176957821968140124164696883250175]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 914557917199658462350073057100193871541892282830538773013158575312748687493483937570444074352308395139223369582308134874529835229774128031758697455008325625759528515457861584667101435053824889725215897827868004167330181300887219777700825996975383115134114939911904113647259178002140850327370755664215403759171084000383132069061940791540688670362004191946804713693493798276871493577578181822907425577007997765218832220209900976213714466298704122928530090383798990326579084335471966640509574447911380827031109680584249903035293173445155442538670386945770630732412211387562009629045134628470640998858847690924454712077727295820135467539508412653332666898219444579888782423252282800609123879756602861831730479750572506606140854642258595724537922165776803751150660031688065156746553087952449496716472127258687908128985855547125319876713236700629321843363895965837272441870963231725924782941306113171776187927454660323487689383621844306283038679996880323724826886044302688284214662059181534185299139892958326140720057718971002206642232442477309840865990489954758257706390847991022935240968123538287872477612489596565676938696214593156525079623861610643287485012550088819593872277004558060096537631421876482324625250530473743865428117129835254166181598440775115192838434002690454542689119627585065909511041416048234287580660621826952861995931834214335199805712037092188483048270715354808271551774980656759415130674366060050084867741456838439489799285077884078582791891683476114572317279813957096795741699120134248319270021686368453421774256995908658533958331307929696497175312026895605383543339290797262774438697207813638493915334396080531440417080399281803318453297706558466151651740115944849652235406930033391706701615450177744352428100723288773856652186797912566021525359569995267710661328290277352089347558740313267980533616358295126232783766592135427520796899651327081854879809316439025809335367746149276646532056308613801270942612872782339139202108238171345963893070577581344456148027239942498281442618396063561451828313495515830324353065233396776420408036288389698463985752786117694600883971997657367399607194264044831393321228013628567653806747089556663963280073340891760313819654912813313213079919104015448648093390354547923961369664121532087884702032000932983987919346648926244232516346804809334427659817662902323482820598848354114005886848558721049441738352622736309639436492372191055052887266455066769455707549744087498564471884824256138719239362990940191854451526593879382252627443969258361972711414822830926747884619850746150962744997129543471070894973576140956770374156388346222323091855019236826793056886103398885710970816504274003233305567532671249611289007141735837668513300137189772837300429257105563830259076291987982980870458997436502557261980072061775040794823870490217053)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [228505280896867840929744101]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 230 s26 17408 (Replay.Compact.unpack 230 17408 241616731426369912888655677196146515867554605691950109097363279850494520364661968694180528108747288180576989716488518346559885322339571182370433147215147813564654525719834620155752868761360264528683799743158489326834892183594260577710191119632182709409709257853853984288679374259947209981188778336642559130788791310063007898080996936630671280868312739214423846275690980915437292511435949728566543599962488944643844968484539529124995728816399339401768192415351866370381974080055044122690465219807465405236789220787660055610982367968414271353668975093175723540275092423056615946391866649221073291149411179046934341856928419454890552586510848296694710460547215667637327598200759046612222854760006537330545862635797620019863675357302465796118211448951744742529286775109078334640547417128486207009857245845446688389691826795651104328202309995963260580361538203634498251197738213421344236902758470262748298138322634514733968919913394881491941206443217965458255200677659199469101597393386474797733769008901141869416964276342086469874997194940049793594388897270443626816860322444436728195007534426021168868106077814672855793568191761495185882262740256874117809803808197076784946477687440633337497769427529716340824033177093063882061766707050669932596476)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 784637716923335095500741328368818156436011419275674779648 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17637
  rw [show get s27 17637 = 784637716923335095500741328368818156436011419275674779648 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have bit1 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (784637716923335095500741328368818156436011419275674779648 : Nat).testBit i → i=45 ∨ i=53 ∨ i=58 ∨ i=101 ∨ i=124 ∨ i=189 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (784637716923335095500741328368818156436011419275674779648 : Nat) < 2^k := lt_of_lt_of_le (show (784637716923335095500741328368818156436011419275674779648 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (784637716923335095500741328368818156436011419275674779648 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=58 ∨ i.val=101 ∨ i.val=124 ∨ i.val=189 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
