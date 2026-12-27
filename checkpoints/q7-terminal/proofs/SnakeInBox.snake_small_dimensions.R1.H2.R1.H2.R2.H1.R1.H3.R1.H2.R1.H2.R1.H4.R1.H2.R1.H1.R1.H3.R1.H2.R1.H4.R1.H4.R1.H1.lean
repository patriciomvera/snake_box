import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit012447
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 34 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 34) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 34 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 34, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 34, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 34 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012447
namespace Q7.Orbit012447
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
    (ports : Ports p a b c d e len = [0, 34, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012447
namespace Cert012447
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
end Cert012447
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
namespace Cert012447
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 39034206347267) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (leaf 111611906973827) (.fork (leaf 24740957921293) (leaf 86321394720901)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 25840603766799))) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582)))))))
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 1204243)))) (.fork (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 83023128322179) (.fork (leaf 116008477155459) (leaf 98416425328771))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 99516339626131))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525670547) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (leaf 117108257235077) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (leaf 118209782161559) (.fork (leaf 100615985488019) (leaf 118208171532435))))) (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107194376) (leaf 101715631349897)))) (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407194837147) (.fork (leaf 120407060603027) (leaf 1286173))) (.fork (leaf 121508719730843) (.fork (leaf 121508719763613) (leaf 121508719730837)))) (.fork (.fork (leaf 1302559) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 1318945))) (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53330676293661))) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589))) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577)))) (.fork (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 55528894275619)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 29139809902597) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 99517145063587) (leaf 125905424130211))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517145063557) (.fork (leaf 125905424130181) (leaf 8412526040113556504708))) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 127004935774371)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (leaf 100617059360931) (.fork (leaf 127005338427555) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 128104447402149) (leaf 128105521160359))) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (leaf 1400875) (.fork (leaf 58827026571307) (leaf 8633913991695816810634))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 1417261) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 1433647) (leaf 61027123585067)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 131403519221931) (leaf 131404458762415))) (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 132503030800529))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497320592) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827)))) (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (leaf 9002839869819446395028) (.fork (leaf 105015777091763) (leaf 105015642841255)))) (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 101717107974313)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (leaf 136901614297241) (.fork (leaf 136901614280873) (leaf 136901614182553))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 9298023808194401697964) (leaf 1564735))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (leaf 5839069255) (.fork (leaf 4899528711) (leaf 5839052807))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 15503909063)))) (.fork (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 119310502125765) (leaf 110514274869385))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 15772246155))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 51132727140427))) (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 130306155323595) (leaf 130305886871749))) (.fork (leaf 130306960629963) (.fork (leaf 44535523139655) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 1712209) (leaf 101553901350691461298487368))) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855378520966094717072))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228026200147) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51133264076869) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 117112149942421) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (leaf 52232775721031) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804116066455))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)))) (.fork (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 52233044189259))) (.fork (leaf 122610379350219) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 121510733455517))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766813) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 140202699612375) (.fork (leaf 140202699612319) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (leaf 9445746396616225063072) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596)))))))
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 128108608643271))) (.fork (leaf 128108608413863) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66527500509225))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 61030211084363))) (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411765419)))) (.fork (.fork (leaf 129207851638955) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 62129722662957))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930605) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125)))) (.fork (.fork (leaf 139104396091627) (.fork (leaf 139104127639781) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 139104396091597) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 9298226494919463764140) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 140203907735787))) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 131407411994799) (leaf 140203773452463))) (.fork (leaf 9372026984762366017742) (.fork (leaf 9372026984762365821102) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202601) (leaf 62129856913489))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693))) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))))) (.fork (.fork (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 69827243696235))) (.fork (leaf 69827243696219) (.fork (leaf 140204713140467) (leaf 139105067229419))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (leaf 9445872513900345131228) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 9445881521099734106334)))) (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (leaf 70927023841393))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889))) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3326211) (leaf 3350935))) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3457297) (leaf 3178773))) (.fork (leaf 3277079) (.fork (leaf 3424537) (leaf 3522841))))) (.fork (.fork (.fork (leaf 3326235) (.fork (leaf 3359007) (leaf 3391789))) (.fork (leaf 3440941) (.fork (leaf 3359023) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3342661)))) (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663))))) (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (leaf 3342667) (.fork (leaf 3211601) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285))) (.fork (leaf 3178841) (.fork (leaf 3277145) (leaf 3178845))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3318163) (leaf 3440993))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3178857) (leaf 3309929))) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3408241))))) (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3482023) (leaf 3252619))) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3506557))) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 12886007872))))) (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (leaf 95667175669776) (.fork (leaf 102264245534736) (leaf 102264782405656)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 102265185058846) (leaf 102266258800686))) (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 138550143057966))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105565599039546) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426)))) (.fork (.fork (leaf 131953878499386) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (leaf 139650460008506) (.fork (leaf 116561118134336) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (leaf 139650862661696) (.fork (leaf 123159530176596) (leaf 136353669906516)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (.fork (leaf 136355548954736) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def trieR : Replay.Store := .fork trieRL trieRR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert012447
namespace Cert012447
open Q7.Orbit012447
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 34, 36, 56]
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
end Cert012447
namespace Q7.Orbit012447
open Cert012447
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
end Q7.Orbit012447
namespace Q7.Orbit012447
open Cert012447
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
end Q7.Orbit012447
namespace Q7.Orbit012447
open Cert012447
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 34 36 56 = [0, 1, 2, 4, 4, 7] := by decide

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
end Q7.Orbit012447
namespace Cert012447
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨(m.upC 13 1 [12, 29, 45] (by decide)),⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨linkRootsLLRRL m,linkRootsLLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.upC 26 1 [27, 24, 30] (by decide)),(m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨linkRootsLRRRL m,linkRootsLRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRR :=
  ⟨linkRootsLRRL m,linkRootsLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLR {f : Assignment} (m : Model f) : Replay.Claims f trieLR :=
  ⟨linkRootsLRL m,linkRootsLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsL {f : Assignment} (m : Model f) : Replay.Claims f trieL :=
  ⟨linkRootsLL m,linkRootsLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 51, 63] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨linkRootsRLRRL m,linkRootsRLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLL :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨linkRootsRRRRL m,linkRootsRRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRR :=
  ⟨linkRootsRRRL m,linkRootsRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRR {f : Assignment} (m : Model f) : Replay.Claims f trieRR :=
  ⟨linkRootsRRL m,linkRootsRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsR {f : Assignment} (m : Model f) : Replay.Claims f trieR :=
  ⟨linkRootsRL m,linkRootsRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRoots {f : Assignment} (m : Model f) : Replay.Claims f trie :=
  ⟨linkRootsL m,linkRootsR m⟩
end Cert012447
namespace Q7.Orbit012447
open Cert012447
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 34, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012447
namespace Packed012447
open Replay
def s0 := Cert012447.trie
theorem start {f : Nat → Bool} (c : Cert012447.Roots f) : Good f s0 := init c
end Packed012447
namespace Packed012447
open Replay
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439814,43759407111,39464570888,43759538185,43759800330,151735020720140,46182978195469,81369497767950,362875617185807,433244361363472,433247582588945,433251877556242,50583172648980,59379265671189,59379802542102,332092513292311,464033908625432,393665701318681,367281180872730,376077273894939,499222576205852,376077810765853,23356280862,19596021791,23354118176,27649085473,57720213539,62015180836,53959954469,62015639590,57718050855,230917039886378,160547220000811,230921334984748,512430675628079,477242006474800,398961164933269543421546546,58794086451,63089053748,55033827381,63089512502,63086891063,34536232497912903700537,204530908565562,204529834561595,169343313154108,239718501879869,204529832726590,521224621297727,521223547293760,521227842523201,21745864771,25503961157,29798928455,208931102888008,490440443531337,477245765029962,472846644777035,543218612277324,490439904563277,543216462696526,208932176760911,490441517404240,490440978436177,244119770468434,512434434576467,512434432610388,244120844341333,525630184984662,521231599505495,525629646016600,516831405510745,31947657306,33021399131,31408623708,33021464669,31947067486,31946543199,31945494624,33020809313,33020285026,33019236451,26576785508,22281818213,66311589990,67385331815,65774129256,65773604969,65772556394,67385397355,66311000172,66310475885,66309427310,67384741999,67384217712,67383169137,60941766770,60940718195,56645750900,302267762492004626020765813,274910391472246,266113224183927,266113223659640,266113222611065,274909317206138,274909316681851,274909315633276,257312834621565,257308539654270,556419732115583,547622564827264,547622564302977,547622563254402,556418657849475,556418657325188,538822176313477,279308438048902,266113761120391,266113760596104,279307900653705,279307900129418,560817778692235,547623101763724,547623101239437,547623100190862,560817241297039,560817240772752,560817239724177,543220758712466,543216463745171,279309511921812,274910928015509,274910927491222,279308974526615,279308974002328,560818852565145,556420268658842,556420268134555,560818315169948,560818314645661,3723878398533908715133967536287,27451673835331179581602,3367337155829698736959615799459,311907879299243541086212261,6174249126,36780085416,38390698154,40538181804,44833149102,7248122032,37853958322,38390829236,41612054710,45907022008,120960507809977,116561923903674,116561923379387,402469848453308,402469311058109,402469310533822,391704363136410020340699327,391706724319651455163306176,31289353326164871090369,33650536567599693697218,394124871286943072905269443,33945864629959086248132,200133935993029,472847183614150,481643276636359,468448598134984,481643813507273,472846644646090,508035851194571,516831944216780,503637265715405,516832481087694,508035312226511,25962752060549764190503219527389393,25962752079892577304348280902127827,101210296533,3179184782133857213496648732888,111947714777,110876397788,461828554846805744978694370,473913975381508598435877091,2476177510334555939557612818660,494455678061052546466844902,2535607095586705494856107430119,295012731600610359648588016,117296390357397353511685126152612004619517305622769,2436553755900015486631912182003,113021456628,2416724952245188803111183749365,116243075318,2416744296976998214624686018808,36750364204313750999292,20771653705709708026163038458679549,295010370147117758516138239,278084965896596592349352193,291386101679666085457367299,102823137542,102286266632,113023684873,309521760167592166357209354,28042366043830084112652,229723062631056051436032269,102284431632,3773395991840173693419877044497,696981374102783336584288512231770890440978,478750269027835068952154388,484784271504135513069195544,3819501137640591642,696981373615926277934134157719443315626270,2535609512110016986025940717858,2525627403204806843238224007461,162185370026511246986551563982979010854,2535609513438380717716632736039,37783417958417406103849,3783299521305122794240196153642,470287788290532664729211182,20771653705709708188292620749050162,470277161668759962972721459,67797605706495997883648211980384342327,309522645683378482124132664,301055294375075096216506683,2416744297419774144189433155902,1881890119114936044387171766591,27009186215327559356736,3723877189608053071708579172674,309521760077484981921517892,170161387157184808187556202357419348298,461828407236833154376339789,3763492480381354750471275680080,10304702164991478401066422056653137,111948763474,301056475002715806500065620,309522645611327497235796311,309522645665370692764242264,10304702166201142054406405964435804,37783526058004213338463,111950074208,102284038497,309522645737421677652578658,2535602259293131203978389131619,3723878399419406515654096589157,2535609513438380746302056534374,2357267556681259363553881133415,1881880445346907620353327534440,32616672055589132177771,309522645665377284733538668,1733320387077744279796490441072,297430878405763610013012337,2466237713242430244858865783155,3773381483992360453135567819124,2357267557714277038278685790583,2535609513438380695726400180600,2535609513438380695724521132409,2436495720376259463441191571834,2466273982050450724810612576635,308303240906033336071000444,2535609513438380711117683921277,309522645683349892941975934,696981374102783336584288512231770889916802,37192671561568915329412,3763492480381408740881655828869,302266581756288516842918278,37193104116044647141771,3733781915305984538622387294604,2476152119350389026202514788750,30830530399284500837764638853992847,301058836456188620449812881,24989077542822864908519858592584082,70456386216624323759461067773664432535,372358007887384040822149530,43204940494870398008804077117526118812,115170382238,461828554846790351815905696,3783298311641415349487571767713,30992789678531565930457468298039715,30506011840789780536677421177147813,479948568225676996370370983,301058541254246842370396586,297423793991242607867564462,101210689967,24989077512599129068293976579412400,479958604479581744309408178,70457359891139638563532955323616924085,110873776566,696975387951878086046353748768250269405623,3060266366442401038075685769656,116242682297,1938453072505124126963317885607733932200379,30830530399284500837764636974944701,308312981777792938081489342,24502240263406274219370601326875071,2047375332365407694500056957029573159162304,696981374102783355927101626065835537732033,691534197451419366315262964140858274222532,3723878398533908688737902825926,3763492480676610742045980365255,3644782009966909996841613922760,2436495720376259463445486866889,115169989066,3773381488715303467134850044364,5709671416650001142840271284790201343992959439,25962752021863695313052498836361680,301050571432061101766021585,25962752060549764298616000473764307,102821302740,696982703330828645146361929322973008728536,213351479155282403686396023352931914209,30506011840789780536712618435154402,25962752096817538850997489246409188,111947452901,309521760167611944681116135,36749337333016075899370,114094019051,309522350517430315079471596,113020539373,110873252334,2535602258997712979467032629743,461828554846790343225610736,372366714822651027402134001,372367305118461386107785714,116241764851,5397335743342004957008384139956039195459457524,25962752021863695313052503131984373,388084079850297972158829046,163514598081719703039442609691827180025,305893801864919384413311483,34831632655246777520637,3050424501049698372594478256639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 104614582381703127819718180744178694757751663969355022849014685704688250223769751243892380682544284854218985225688874148598505882178893194758930060443227824965821976077443096252541467223327418274395313793919040591098149179923197930991478746052657480836048787815177850108663251759806966276954485634872075939795867257395087786657909951762313172812435651370980197571592433413720668693451784673957347425320479917894082225675132858032986384855245246684895013161421629339181894609428316057161764394414778035831543207989470497693712701612407075444091837663753638926584036690522434912136120122977250780786832048329743436692819285298798855544364796430610521482378176714297427301013515549430659258096817534421356984939007337341118902641454556687351314149049289061011311849787770905144851510685967880271746396122756887802543334172489009141661624888640106314384567025402569570092068093298283780265644906192454901791321952958478545385301591735007879022029780801258905286854712520678069974651550051047260047918889655760484434728531790547947163401508953949631720985338817601825271221906877546000976404614371216474391399285420145061558253155345563991903185772416099235961535699674027384088280531546290704213590476456368821593838029870750051889887485383522151997492435857080230447462928274224915798991748479554383036954175809760685784540853662915971840649872699815814667438313576282299871693776071424027445967808024405816996629717710568707398796267958645228618127049678194695900719306225249222283816269049104948654030601103083580589330322274803168284724446246233919800018397367563637585681260177134308460689887854359498782931131755616093528341217996720114159535784951141085870061576953033870271144597473817046448581102507407263134127968817392236510838897691946029519884724928416924802001431478740930534954706424327559626129402620950597402742789684387456822553365400637909432122320861920381878340122255839434856351996126220129518950338032732382439347557960173965445979712852811951676933309997254436163899149503333200853383244644587880108421054951650835808253808103303579939517027239258338721268304833022951698641724691326956518707385738657633782589273614095094156892981687707528464997702622449461491737873806573761137671963174706216102318373127296372466513631481657363028401333140071875701060568819959145096307482907358294449622755506709287110833713308960247075499273585542446377638228761076617401417203862108833074368833246374287774171723719925552210448217710512969874012896313734077394921526970537650711575393105635427852579810432523937112145253113741891708213517827793200189980799821591603744673190875565825035566521109599803746226859815812597095712718504381720198693150865589674106086406026002254967369286258993809963668307304701881195912606001921710127745615205812820481409695474897559753105642314315744031982235852265086280571448916625282029216101831922599634678491356803187291687209449073131951536628027754945648206189719798993705459040282254072665604379481700801330676856872723318474317391992001965402180433782175947727394035713333540794542006171591887599195454776006919591535218990844491127609419767656857320731116760038034095322620641934559727895094801230735741783688109506802623428879225061277514244665677250988637816657362568218649408845728847160848068203016627577092108710664109221373696224573328073393671337755909589131541974441387737296176382088399549896152647936277497895690369303205342726819388820272342374832371261669901819224722195794833804685710847950359417033505011430942303613958936350178468701289088785059282400850115438976394366581034000421180004187499245809904004646007865241737822644549760494688510831678947293264827831312633191687546300822855565983451609523685360018569608819889292006202474217527310478667980341574413468985679115760482917208878746108888106566144700442016470177679193887965072622072968005762818736286177142603642309195849702849056763615841513075686157023708837840005171605220143502037745358486656415315936738242538564855376691798052136934379309632102990747232270204216025157052477603632388883627733160400339002203214885943251086399824774162697476527052365836784158826795255165630430773551516240824847544840234862687547446963625042654397316568528525335504988368882919140980232058891111611351529393526712063689045900265354219220195227559036192613111238667644277096450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [111949287936,285340734711801393967174146,696981374102783355927101626065837685215748,83086648750900355681845256572353122822,680645824944624516937202231289189549871634,489630011036498777707057685,3723878399124258614864468775448,32470161148251430588954,84415795448678549124518348053125009948,454574999821002989960434206,85080896283817780883480220993607143970,2436495720376259463439580762669,307094608108371947339878958,85080409535713575534448343484636205615,85080409535713575534610490663407587888,304676756469138290944414257,256314707179050564649095730,83086648750900355681845256565642007092,25962752079892577412450068075024949,2436488466673677744489534001718,32026394321216353145403,301050571432061103376732732,470287197922664710911758910,459410703171527897864081984,25962752021863695313052498836492865,30506011840789780536690616122511938,33060384698677232177732,232141208409157646095979077,5709671416650001142840272022768066078206071366,2466254643221887598878313484871,2515764992124405370963802001993,2515784337298990773606111056458,2377097571032919202356698878539,2515784337298990676845866586700,301058983453621070770016845,278084522940507657128972878,170161387157173928150219493876086674001,2278072040624558996555669770834,170161387157173929478132861205995131475,2387030107042360282587636503126,3763492480381408751883483222616,34535655962384952005210,31583672463447323906651,36750039967126250623581,340930363831955191593767518,336094070185633119124132448,423138205676134613663027809,406215605402765844656951907,19554540751508868847479372302324336,1257898213499540007081870234225,1257898213499503969488221246066,3723878398533908715125376586355,3763492480381408787059264885364,3783298311641415378067088446069,35049271596843900279592537636475510,696981374102595161235098419262847787504247,493256788495342665231176312,493257378863210619048628857,113023029882,475112864947218479671546492,475123491568991181428036222,484794307758040261008233088,109799379585,282920816586834130061038211,282920816586834126302941828,282920816586834134356005509,282920816586834128450425478,34536232493510022730376,27451890034504525222539,27451601773342047933070,309522645737428285192540816,37783417951811477475986,20284796639806441709963896967467670,1733320387077744306186111586969,305893801810869576514278042,291385954105665107338072731,2436534410725430145565474787996,2416735833167861145145346495133,2416739461273719756116578144926,37487134910811498943135,34240472021809630515873,26043881732822558899625518589285026,308312981777792936201654947,256319725251937743998358181,3773396000105323926129932505766,232141208373124451030962857,155537688445777277236388497035341140651,302267467019816075650634413,2416735833167915194939288752814,27156778182317086839475,2436525944407211570107343934132,34978377824552296485558,270827721143586542874301115,160190797717480926928280161294508757695,85080734004727866412452671873484853952,696981374102783355927101626065837685740225,297428516934256593191146182,277154422952952319775224271699651990218,85080409565402373451361176314947867353,2218658173032206713011945935578,277153449228916991009379161167478526684,2387020430027524740010880537309,24989077562165678022353925388538591,3921925832277013384419533460193,305890702469599640033039076,26043881727984345999176293940335338,3050424501049698372588841571052,2832520458062155433599218324206,26043881727981984815934859117728511,170159034120305716903096051452288176898,308313129279648350223536899,1125473186273193690495435806302118689965776031868654345,9612937585880030404177053209725538007038655396531092525841,309522645611320897482625811,380168002392596665094567311982422365111180523290694426,2436553755900015493231129432859,295011108088942715088802589,2228552016921805903403476980512,291381968834106118040458020,2535609509748491449034037269285,309522645467177120492655398,309522645611320900167078695,158193547971970129710770387913176585002,17039685887048791119097532441885587752400950061,696982703249649489134168797521465664574256,2436495720228595432264582239025,304677644146914154834727730,5397357526731373475494443725714463767805498163,295012731672674566862410548,295010370201160965587342134,1285058431381436252327498250248367411893054,85080409585200949090504828480282989383,2297893588806168727225953850184,309522645467177112707240777,27452052210267646137163,224885882604043194320360270,34831632655242214118224,2436495720228595419067758449489,277154422952952319775224271699652514646,1339506269842891825582891323307040767284058,2357267556533577324573147829083,25962752021863400093072131648688988,2535592586705766480249178592094,295010370201167567220511583,158197361104602996403881832455363662693,25962752060549764262578405214032743,309522645683378491520422760,2535609509748473419229479867241,10142403264407387126731452154549098,2416720116099134423836301366125,2297859734160186512993977930606,276876482852898333780480879,461828554846816746537980785,123626479682905264308842688850356736883,19311171596153290128352630305919862,301058541308287839143498616,229723062631075845329589113,36602375944750834127742,34093618750726335107968,2436487257009826217531498337154,3892234614885201898028365321092,170161387157184804055089144904447497095,3763492480676610735434146157448,3050356800613450082206221505417,3050424501049698372593137062795,4050661917871631396599383659405,3050424501049698372587767829390,18243686561005654557808087485114705637470835603,1065681701128784267321395332142932783121537472054203290,388084079850297963568534427,3423140386208715677,309521759915285021760066463,3763488853161210035830299431841,2278081712621411723947773072290,455773889440793453876876195,162184639830034395465161396604795720615,1393966071762393435437805553917629690614697,3763492480676610709049088316330,3723877189608053051911195857836,2227012519653604516969650643044061765899181,301058836456188616423281582,549939509884731427354822205739844720661425,85080896432393560500852723380489982898,3763491271455481086042254513077,3050435381382074904257051628470,2515764992124333313368958768056,3763492480381156539303864472505,44214974365898902536844484252674918008472383722427,2416735833167915194939288622012,4288379048182855850182652728253,44214974365894249751705042562472903095274088567744,2535609513438380717724418380737,308303093242002159461766082,309521760131583148199023557,4120019202840080170391631827910,3050406367162404153156858975175,1355848464654430051047785915155533694571465,1339509593156626763700139667943455117349834,3050387024349290319090063021003,2535609512847994848568916415436,36306507388855183971278,301058097577522590191424463,2416724952687964710671736804304,2436557382677474330519436202961,25962128096456822802563099775243218,2535592584787124941598610723796,302264220284781517201019861,25962742176372263129407868882031575,170161387157165461241957331623514805212,2466258269556624620181180453854,2436525943521749829172438275039,165508034338018910469621855349207012323,35049241881443712377145271124759524,2228552016921805903403476587494,170161387176995477069626962895728022506,282916093842033505268503531,295010370201167567222084588,74445774203715786664649797383481398254,3723878398533872664338930373616,37783490022612004639731,2505882025615091113713096004597,696978712887878944851374525505055321363446,2436545286334863663240038781943,696978712887878944851374525505052100006904,696978715159736605054662801764389818602493,3723878398533602450560311923710,307104349142302925967627263]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 92791258847205318605253244226439509485949204320517927873201946144130701893976748294574185937567783761362220342897249466814659187896815459213382227538461548857130589562711105046635843522243807095076577348629201326706648990741445299146549746351366345542029400131673007750641150145535812617134168800529017419623782350022210082635271282064383668516301368579072912457453641910533570333636447830286055943867662238393446241824991228760525812508403400292969581704586914348283836799627971769675554488925261500392210180440817681841841487393240907421298926977559392344514384508960403204437866417109278348175020072879973021509950917059132772470219501819816043540655778578269749478683103204381110116665827525883310072474049073299906777091825287255138742610016091805604786536726606959309320989787640069635734806980885084420494578766298328101116346931587877468169292746160273419652104085754675529526567372731153661555919864547560186546442726232580984707697482639438560046338180362678725479723593363091926441612912551671577794677463446289938672683515719681070624121133085972682637960563918356971951677473491759922162038390098436529718714672409172757242341976630294595718411639770150347909226928796439973803633413815850962319419293001329381926045863041712436803091398354667798423692397744959620468217062275777641620777520614696939500509586847734137749293163557931511460552623530491754865985597990747892414135005121770451169786006618800463691932259499338403271515515310940350170881052299964352807778519169440108095544949218629281121751552313842615777347966727466602070530898642422917686758126679169846207691637372309649529321175496576688270572180737440049304732123044122810791553086087280777730501605856230881621122338283609008837455374635339279308328600308335716728480684421388026252215035323814907429229961441704684114141044043614363629933409919595539236127558986866733660658987901898199249520032557634524307550617781861702868074019535524551978370713849869072942234519904650727655140814917651205543189582714536412209693596323363455702685602389370032741018316030566609001840785738096796354764109688078168383705439179261259196142056878822432650051353861432968359728429852644997212325594723625701155091672446615503635089415647230771514648730622321950236769723513475943858289200138736160174139940263076771180889551842052602380846612471433908798622057834302576896424988724012221067078962699557448986594375958631074771208553718622239443105064075100871408730715425617623206958264633386595257160063577554339954857790528539031305629291108930512170368450186539064715800837481958511463325781855698338095358684667199391801109742299296198969038218224096636222575605349258373233807136193447117582861319147442769827783407547956264063989453374320711918130016250540402089597129465027042852500243543446930840442606156229925069353345096688697953267516619480032740280902642716182594388928185289565434457531114456338629677363661777538651514568280861675079913827002940425003280552807449097049035085520543765037153991594766330602124859018622894617283282677125441898494575369932035159721111332184241261001167242638565567695090751481547247844375803989361545240828427593548120328900902536758574844433712663572410337130980655428178375160994217480194668781981066007036412130648062510461334463442738560728428495143654894406006852041739556559463574470323709200346377229677019440334144141823001837106088960240906919538134543652186914830204173551259209256505786855986966509387992234815871424115517593550253237346141982768528088443604957334832496845922499980210790888745078861133546468601708294059289665774272365020516902229210324857148737771786045430387264183198725185493705147576330021795933699724288085021327204710549795919648401741300324167375334027880453121991624883724592172785496869407719507555910615888184105226130788303129972178950590875308686147975680713671396505581129310)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33832128924828120125821589575046144,2268149173217337386396398392325,3723878398533818590357076349960,36602663981589582615597,2515784337298918619251023352878,2525699947904559654834551886895,37487243005998113788977,3050406367162404153155515978805,37192671700111676970046,37193104116061560673346,37488324131611509560394,2525689065948707451321907483728,19960278086147424687370381167498321,276876482798848542256010322,459410555597586292834473044,2535609513881102575493447619669,309522645521233511772427350,459410555597559907776631895,279289021235282238562309211,291384329711228145885451358,302264662988605082016060511,454574999820965605759784032,411053227052551430178739299,1238086335987229865071686882405,9817805478959668766838805465535592,33832327020622881016240913838642283,10385792185693475230774514389128300,304677644146914120743425133,15091123008167146522075523541242990,19797929666752245540180834546455663,10142205168611741242949953351455856,67131287827721168169719828957738570866,85080409288071160260177547784528467059,2080039781052617337283866620197561972003956,15091925293661563170064883855922296,3179183572322485750752964514937,691534197289090749127813928426111381804155,9317956058758073430759218042018397655946250032988809204873,2416744297419774144188359545994,2416735833167915199338140570763,2535609513881102575485661975692,1881890118967272017599482238093,309521759915375181981062286,1274166735317992956038679418250483600266387,2228535090779487476296339362964,280504588657422124186735765,1267796893830737750308275655830,232141209256012496925922457,144236329477869022768143103281522873506,3783299521305050719057461843109,2535573241530982873046192788648,309522645611292308568741033,3763492480381246611295070229674,309522645737445878182712494,160191284663678515975019082395018630320,25962752096817538851017276697384113,291385954105731089848112309,309522645665377289028506806,170161387176995471461114108379293095097,309521760077484977357624506,25962128096456822802563097896195266,297422760703314519340651716,1822452069906255648387078722758,225993748123297664182642430146966754503,304684285785520993186747592,3050424501049698372592063321290,74445774203719413442108641271005517003,3842681952546502449131768648908,309521760077504764539868366,302264220266753909519619283,224883374315408254658483416,37340732067864687482075,461828554846766162560095453,1747775317402283200554601264791981019763938,2060155902623273661480957252836,301050571432061099081241829,3723878398533872686337485444327,309522645737417289002292456,1812555803146926324958976578793,3783299521305122741461758973163,295010370147117773816501485,9220049947518342364630779733300458028390246252816864777454,1012748121562419363268428543039043153302770,4040861164074389980213006898420,3922018920302993473822690972917,3852694278103012178428340016374,4050764677304114359831013496056,3931922433532717853440697570553,32129178998750523526055038532621562,556773302932040751847600891151002197351345659901580540,18243686607529851354858780431838919354449335549,31885790102850254518607882222474494,1012750780342929491594304355894836433392895,33183864288462657484598990573081856,556771110679552081075245198691252861797019816948798723,1012750781316604006905566364672278699119878,8296568741402431440926244781330535959532606732,308303093241988962637878541,8296536079611794416184338636058860496821032206,8296536068313599910259693291662879780931573015,84415795567515961177601501204367512858,2436557382677474330519436301595,2466273990020326920764349256988,19960198792695831695346800077247773,301049538324314384410580254,4040782583748739252703300097314,960870833617900411459386097825791824718523878904894762,2535592586410618531096072557867,309522645683327902709421356,162184315222353895374032518914072778030,309522645737393088470422835,22068182769256617980728024725067062,27156904261108635735353,1393962083591499458494114568823217227371836,170161873984536520044035408511364830529,1012786674935244311597114647679235954382147,2535609513438434760912161183044,3179184781838457049551477839173,37635645818847963878731,1881890116753464543982989546829,37193103907133142898000,1881890116605854540605524743505,1881890118967272017603240432978,1393966071680748764393665867631864338781534,170161873984513550453480762545056585059,20203617472902699031936261636822376,696981372966463282975253967034955984934249,10304672454430092307594128318240106,88063770528313681070928075306679881215021372216684,30992789678531565876379096182625645,307094610071945784262989168,309521760167611957566510449,257527470606111626542814582,287133369458513521128449748148562957691,3783299521305122723869572928893,8296536070307198445673000055500412241913714054,1393966071437904593545115353086221549901196,696982703574217560394166525173456816280978,7552694796498404354064141442168190736287234575783306663319,4561080914962949933082236639145429298589737837247573726619,3763492480381156550302202992031,37364448460065624478158331584046646419110259925127999301555625,224884112257237610619803051,556773669422650701972221001680412709949056171641869751,5068776062986056087161002000307154345221654749637102713065615023871424,37783526016212301485507,2535602251027944918289034843588,170161387127407751896923236530359440837,301053965632928879660013000,37635303532075701671371,921959814204051972555771734071733675455733049170531790,170161387038329262099406661615567574480,35126762546024131368401,31731696813386354169298,309522645737428272843036115,19148862829527799074737348799174100,287751354254497071139165653,308310325320560923475383766,305890997725591199973971415,305890112173789270858405336,20771653705709708188312412492731865,259946208121448173377918426,221258367852090647583954395,308303093242002159461668316,259946060457416992473519581,18661936446235444919073611968222686,1257880076069948437562737530335,10304672454427731124352693495109088,10385851615280202633383372511417825,2227012525333085255161445475050470986946018,84415389889574636852173257515528230371,1125538956746035802450326715090278360253476283946833380,18256159475756885799462535100700134,1372183347169656591304914761192258002523646,84416119897888221800172137007075169791]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 27301708858149236033408852906021061114449948524519364697957060795734106215955133208839888053561681013664241883806433866379129065346116416643155608452683998474602374070984821068090666423154539429947792366149739064401753218677164590705855286435715350488478299917116928140919391675158674769781906079935338784778259637593154661534225872440357506592289720160189686386502248674358567135644213603937333348723565354524982845859444867855263425067343988454985691429719590994613332037647371410439767399595288467101589585623819380496036456288599229606626468869632451593995187742989550898905309492913266719942381044609497853393936198148539527419200687672338508295281217697474005402542173992561903249060255931326528200792602769934785656508365774384547722403007577237700592607033030859107298027938230624311361246649277943079209964160285994978694016513128212229481002629562334811036063429115500627968518228322185593153601477702423684422750515164382654086330727710801126110084208944399876605522017628289010328431547060416867804558105322746764348221037163337587171333618823903464292979778921349194015648651737502396705588487634983786683880450012212660553973306642155705552905998382056899414982417336957413716996707643754954973792557543747426916615026986364734164329350748035675871927101726640202641932210070587180522785307687243805737008404593570734149078792062780193902194773049163709353488334403346767536871806696733321307122738766149448215314430122102622559989482789986387178579164908193449806916467970247664404577038079540244910840582383895658447759387448665968772880834537683564621845582184259762550805431130862311815103310271258927724567570129960943914287705791478765941165250729626049088117697667205946580368561188927217185540975697909152815442878607720882733992111083503992020662626317305448251812550083212525362595300132538859212223612981338007392279826457565831523540205146044736572675128474461246233397951660428273097869711937401305970414293802797421407910900467621084506559109088666384236759246186940348966003712667948538301683186589556583451926733800458233680888589901582085661487261524703591503106705604699641955127264872186631255394440043610926340368008276754783192051524460295628248555081980441645260341899821430314312699985066123775686784641787073896625811698309778938999595854835495593491710011263759751943228408290308333422485693379737594751074266087698746793967623403528642430675284732963094810494784661366811235934049080920743520127214935528045432448994606971449989920990041279798030956757117859543149335477649142393601671216948379280992471219627625813952910115310842906733201177516177920276135219561830030140885069125736933899735186519160722004726633730654274227126105080920905982386194520800436663239705650700985745104600159020539893428601346635729729725196625949111583580291667901611275584891827269237417890226236524456102718334144733406905944628541011736923724710727393203630825639794104113390255450496638269747455999230853880601357828411056502509897206043563825690176705781078066651197778334087882556668212206632453013694324561065591465712717122549996248390779608003273404271800970231523353132037781061179983082444318063010057158633701720736971006681074331547261183858668572436345778974342677129017604027235264601769363481792762493755105183778416749130160697076027826633920660345750115046290221267816686833577483970118016471913193118430068343148274177986903473649486798619482577258542967933723107257903839037932756376657749908263661544734441034944869523390292450518401897920344482272985716175178924245932148413402672484421718485779734297569617971640960520803180853366285517698392774340421826104456178211671999835569379689303079723171931203175964685072460061836506851308934486680436133765156461436619634)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10304702135972683325216325318252032,297428516934256595875501571,221259253493999756571612676,10749993767720333281171622076746820281714939398,2268149173217337386396398949895,20771713132869433826140116972541452,232141208373124451031225869,10385831787687245000189298854499857,224887211526445537835816466,1822452069758681695797402310165,3723878398533872721526152500763,1246918225531523219501006039022570714240544,308310325320560923475482147,2515784337299044720041395033638,259947093583189105867462184,222469359995307095705196073,309521760131525973862290988,30911660040108546434440618560198189,2297893584083135722607916258863,299841940814130934613448249,232141208859506613449037371,1238062155109366094078000535103,3783299521305122776650426029652,127620979520645590085959339207902795352,309522350517465499452085853,2367221851732320216593109096037,3783299521304528244314002265709,309522350535468910897960559,3723878398533872699523302987377,305893801954967176964019827,84416119897888222538150001747999331958,280497946928776286155478647,276877220794718876200474232,297423793991242609478178425,37635879973044040308349,309522645683385077314590335,304677644092596048650212997,1017791214227927064858658581561290757905919002899256974,270825063190952745406731927,2466271569954772120498770581158,2535592584787088871020418602663,211586961295182409473627816,3723878399419406447471489750697,83086648750900355681845256570205640364,691536856232048340511687632346929394357934,766335836433808616182557345210467535183934344572704436,10304702164988673973479291074090766,33832327020622881016240913838118671,14318407026049481629844376046253218470037198611,2228535090779595582482363750167,2416744297419774144179230381848,25962682755250377431154673724069657,24989077562166415892116873770604320,85080409535713575534448354480558085921,304684285785520988619183906,275661653156333624854222627,34535655960183508997924,290170534095339424681727781,304677644146914154834728742,494478110022474897440249644,479971000187099347343775533,67965491080571380840771593158081322918865437005614,4050764683650226743725462722353,282916093842033504995940147,160191284663678515975019053803954935604,34978377824552023922486,1306838495002627783660961901197088123164473,49419254876226011306268572948453685455852956287587129287415610,304684285785520993182586683,36602159508052907956029,25962752094399687247816815367067464,123627291167492570320668763650434275147,15091123008167146522075523541243726,479971000979847245467555664,470299594422930212069906257,484806704258305762166380371,493269185067674557594015572,478762075232299007497541461,3922018920745913516358771316567,3892308362164337709785631594328,15091162627084697228513195717695321,123628021304512022588186175183333791579,15091162641593873603720533023463260,16949579115623350198289992659871145411439892321,123628508171475402130541597890008553317,123628021334218952768773451411726931815,67965401932045071319971034514090819361024358225769,1677035132207718985038298546093471667361643,4040861166288269535616014554988,16771837424427804387365679667420944575404742510,8296536070308415499187944383780809534018754416,123627291226918528204793380541644085105,9220415133663525293661776795051391201290871694443175024500,67965491205812573697534512931294530995254523893623,67965535818194665686409142396765006610418067543929,117293802969997526601546309756686080473515557001083,18599834260979230348317324145848070723873838973,8296574196556641309587612666975940484497643391,1137536423686868851617105945666471432650350565379676033,2525685431496448285460685854597,2588460980656975270947849005401348724560640511765712625053130997340038,1012763409550471420416395488981861707945864,123626804300519518043879131563403646857,2535609513881012512298602764175,30586943388243852857990029369284496,25962752060549764190501019967264659,692795989706544498315922369618764700343397720043128191747338573716,137389450483297442862939257310083766615898878777241,232141652194001265284781978,301057655846588688633403292,1393961414758374127554054072039707307218851,3050356800613450082207563683749,295012731564574978445973414,212686865038518680231668419382079166375,14318091182861026305386321031659626693967779752,8296574192568307928551667445364760592991950763,2535607091896834189970325149612,25962752021863400093065534578923437,2535592586705766480248910157742,11419337386784557484688009842719737517088085953,6228807262923702725684451211574159686413619097485424007109,3783299521305050683868794787782,297431321127621364546639816,24339961177118580614623372737943497,309521760167592153471817675,93547479546857567524520502967971803514645409241039,278084522940507660618635216,278084522940507656860538833,278084522940507664913602514,278084522940507661692377043,33945864616761186129876,2278068411928746927942386128853,2387027691404330372971764717526,309522645737445873887746007,170161873984466401903523665482402830296,276876482852898336198137817,276876482906941517497276378,301058836402119036642301915,280504588657459513487661020,309522350535453520957970397,170161387127412587895421671019688826846,1238086333625758402057611089887,158197361104602996403827767265841289184,1219695636177917477948682073572731567020001,1012763410524244989067491041045202359588836,38571074316754568680343761455848315825380597873128575289759717,1393962083591578686656628887204007910381542,164842852383184686497463024529152022503,85080734004695224972493117330371516392,11330085398019168948430310312525054125167941609,137394892180912573541279855301993647252872681527274,1260186368720299991406232543597680145438939037133740015,308311653486127635640915954,95497354509924945794485808554916884763264322759091320144975914890670589725856817656666111]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9635403817277368253206196864454318324804574408090302144196503794257473837206616714263012725091239024944387064252210670107265494805586025093367765784848572985237151193302139671433796385657868317708412599573441022486235055181465237424273342493211196622006513148624834404720856412485242527375619813284088956319380842175427093788715894260564640250786667286582436989867325227517970103368194533966277911384685335353427044291395096218289442126574438743484929020532855295215224855975686182995290220963968654764919931538123936877624420445230608678959436369302609537869518772251275879408966532289219090010685456086215448946615877331700790083193307755411610678265654312912678177732761497217840084059215105615947516709060351466206899867639895552963665936440513974201380703032415534052335039390912959338038456090300767986655996262185749529396393917445385546749930014842057347020443520436943338552368068706976401186927796381655222715324273809202337130425448473817868686670730775582944312155430645583865860245634449420806337818846009867776242029240274336256500921632701248473324025361242972353619844247062388090360519066245619988813687274830946318178239559440354014934234679533900542216786300057094905149005535337530438015406966270848770104669610131523287808922161125957003802139691892803355310476551845803963746315272580272641088569424138948594467249552863239705254571153467393734537124179360702010824898858116816581875367343413545223298969632319824886080648073212523239221051848920196618937058791040055799864186505482780415810372600970201012623508998073390662249584439161996478736834107217677148463621894635960431871683804227401876664970459712017211426202908460040638470455670861866177179839496313498912884764565616553833380368390871601514174389464472706613452358211530007191778339955712414531790992190084378825121445042514153912789228739134345079032721390944175684353013493287110736999455908236280982882117340756881248348967371299023195523938375139961492752143679692052842382388665202937077017857737920039688459164100584143507526727985220563933846825083754519847067349308644728126351120923983657500772232410111868713604790302957237564300778985538181856816127297964069206236641508218317919406387401833695421119406709940810854403871809013219621892580153688299693115527217577935851249496869105575040726433074962378039433947043293777235059674416771178577237414437360573121362009681477615196363588988116819542446746683092074631578305987355654859633106938040055062539346426850449389834539559074404663731628628667629697769663212192837918760440057245299891093098672499786622444634828713609644834690096045806451815043400824859013595965491715563241363895804120659219733574521061752272701582603961154808280107347359162122613514793613526612236500370165166922952168085231355524176076393596545820758846761309135218844351229977247438882597197069496424669389980112840476557667979399877244267827279009602362810964312676318731562523311626942915938366919317315595688152359897913930970862995430315282193640468597741311908140790002982907905684347356241713288623496880396030649893483846601446918816815430399206942914911137756939597246680609477980635906380691381149420401605673736320058609436755799403711964891517956916703243747816607679101133772307584946739137604738837579800702641466995445929555356557137586063840271812674417609986418080158221979505874286663363690084760933056683206502004146576010730349046121494824062656218400195766800593000636948406230086054353107761286131276025683477682602132573781816731134953422761115525950669098874741978303995713114406233505496817424309347375928696543819604341422229507214336346843642464133351933900732337100813329988666747963428426234049088060129696)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1393962083753946909463296841440523051669513,315974240802853426629376099292156826728595020659314278811940198419,1393964742453139220398893784916282813782036,170161874024156645930265650454010337302,2387030107042360282592199907352,67965401872147396128329441780553856649998485067821,16994180606020411682262388080555876552459393108,671442598231360231041407478075843124086313486788051024257169659990,694495722558527798232366162366380016399174890613807195,18580866236196278456958032342227036,277154422952948685914143639314405398621,36454369578419421517919,14318091169567123229879875365145215125485820013,526612886539798995745485195285571461655061436815073416769644697837,3783299521305122719464814516463,421300193136730744299998282111377944045515710863775859817124894966,7846951923029164791974144001127069410724291554034983639290,309522645683327904588470523,309521760131561158234904828,170161387176930189171688992230809016575,36602375933722696128770,224886916252417603112081668,34535655960184314304773,33945864616761186130184,2525689066096335495486969780490,309520579377813059704035596,309520579377813059704199438,36750364191115850881296,305893801954967176964020561,2535592586705766442863904201042,20527878483044863646729603318094205,315974240802853426629376099290827274184531378306999186447963822551,309521760077504773130820056,766338026723564906180752801091028576034541536592435673,272037974930653506043419098,34536232493510022732251,2466254643222392074609446689244,2278081712621916259061392546269,1143453310478727458087399479262296557104146354028747231,305892768648998296548612577,170161711735163218524571447126386350562,305893211515041630182513123,10750222466051739980066223241449927624544295400,27451673804524988504553,84416120086082913803342902408424954347,315974240802853426629376099292156826728556335033086610678887127532,2436553755900015493228981950957,2466254644403037769317570386415,309522645683385090199984625,5709682305021128614982271691762444252172261874,85080896392775852466333774888106891766,2367094903008582612568322841079,2535592584787124941598073854457,137389450483297441889274643104236637468475335023098,2317700629729882789381658188283,2971186667128732985179490130428,2505873561068372577633028610558,2466254644403037800103895964159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10852246887996148203266567548983283789332612977172441838114639722401490512923143366616812178024511195367211391627373148484363024597792590195742930304733568043519217037430666718371541864563293656480791325000585231652163746365742483140473011874993489067213672396511885422274042457053179521502270015948613580423317857600841048355026717810868598841586730854023402336317932028648848901897893594007527924498894920050209475706488389226917725342210615291842559670462617388746251817887208982313793742274698969316509858190775607528193004578857102653389140118479594507340102188542318988947123800578771637027327214012849405042845921938919352728246380007162656929210259516273969659563177451279437783030417865611357484975866379673092370578170582921062288382145841010740036597642756124058007815030287522685460308600996375908628904673788454771484420889723861694648576768278914711660686783348650194051876290649972669511394154938072273137473104980334297399224229919491795819499343248056301770099113533260741099519819622626405858721488038497378342490592147611111039556927039636439000591470823816615505082575279723731691538764297548166578937699101914809355274522516856648375793387797820083151154259413686530501254035686905131539225448604358982883824813870236563686335802454011828643639858046314260911594368548279270717838625807638587856019960442881192389293778792270544719183832211517158254541956952194636090667357294299789265875998106244700244594338066390539651980552620446272826066064560069789561319504905006607977203751394357867482496542086981241295477255268372541720327994425202218219773869263439297586063725710428416546358228882813716283996568700797643379314456520480469478982237283832944107077489103447667148377198325285149512588854667237826735911777724510042467231336284375557289653524434151656309539941645362664705779033120095904260291582274231563232393793654490680369072331165631207442613443042394853107278568638745234738979617476579822429177465322497317008824402973040286367630440704093666640781770359268532036641058419230742030065272712880339167863834938189209783449987507197726664164044391163834456827772250802314886632015420757585705304538548410820971098391257078027701031507043305880005629071859026249990765515629930256692580923467600367345622781833101122473770578172573369936686382463737296672783145985798066636814294363861825594321269229272855279724793625493517847634275088310727733802562128700494458486066169755932476551151217511469766490750672186523236507018549992158226059137892566406105253068607520414671550249789568747935041221269765430602004491045774478513981151237570121516375033124859944273274067158604510586336085083879686318396171813224176058801495758746069024443417487796693314996156318874219138447575250785838639155422551198069611330632362798055802510845617926970020136964942459206095055293372531196736369035117961747761604677563124303323875183186533664790268843740943004384278705228431387949962445671797206209250982455620156370651997733906730079192848822661630224978547708162364872108940198272990692315674198622150331592)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20203558051784798136689548140026372,64482950115791895160666334893808042065158769120012558884903442,1125494378359194433327183467499174301114930527538518548,37635807906653909359127,301056917940763958685014557,3179184781838547121542683597343,301056475002671826032466464,301056917670486403828226595,37192094951266923747877,282921849910747035141478955,297423793991242603572075064,19148892559436278196886993324808764,278086146560290305817254461,2525680601992122576216577088062,9318494848278942202389406429819447171357968758594423298629,3050424504739119251528302041672,14318091182861350705142466237499585314725599817,20771713137714434317628588924148300,14318091182861026186544077260263120301235935827,35450739635292867769319079337669546387998101202565005735446098521584474721,528257788446475393460402586519970270518654055570415576687864093290,20528284579370858365524945493891695,37635519740046482905712,14318407021396939443587215975084964574723218049,20771653691202302502401962594343554,2139948091609440739123470255706708730878597,162184477570773288781391493674276035209,459410703171459715525679759,11419337350230544132452161086716098850059623056,281713513756401421365615249,75533640774971599205758955238527001024419241940528072976276116,153541249986722924007852920435587750549,2270487580685941199787120872969363383949987,6179596774567077741310829672850396624289158064603349293789,1393966069733934586740669001084259381615350,25962742190879372964783418978605815,473915451301185078440499960,224885881487146087342906105,682509580916898277242752324952735476001001896361630465,90622558075951219630514513162747788385167735266055,3763492480381408793662777596682,1383056429903547375892575730292076900555534,151550166658256470671679849866598980370,1393962083835076601077429068935631407487765,2060180081139954184440602860311,36454117244881982003995,10385851615280202795499763614620448,139581702939297785411059506744557266308902676142881,20771653635584778734252328943950635,11330134397353536242898578528489651618940001073,6228636631874786157549061121518723523336875323080433900340,253892851867369735040196538474715618103,89892610285578024152514922124819787290639052118848,153836785600885231371071275820128882020984248638286,3723878398533818616749919837009,1125494378359172649273850008038646942151954096639449938,1012765404690846372334294568327643224906579,272039156062743549515209569,252695752310735392380623714,20771713137711483451103717107768163,20771544752475598761963195398429540,20771524945434970195878797012441958,20771544757314844211622621772323687,301056917940702366169635688,301056917166045846866565993,308311357527462354112813930,308311358410192070333242219,286550103253231995425987436,308311358338134476295314285,281713809678963120021511022,305893211514971241574112111,288967363822007569906211696,224886326190820803376651121,288967954117817928611863410,281713514026654782403189619,252695162014925033674972020,272039155990685955477281653,93547211785430796910259428139480479682469771516790,288968249265727506011200375,224886326190768026818517880,224886326082681635761625977,20771713132876665075928783182961530,18824344278290913642267151318195067,20528066698292148318580124776471420,252692947072462932190698365,2525681811507571393672951700350,170159439827960019137839232812580674431,20771653705702919029787375045516160,20771713111114525105757118049098625,18256010902396004969420202314636162,19148862845247819802980763767217027,20771713137705137104585426915367812,20771653708127116403054170357963653,19148862808976060141312836447837062,170161386622328215720553843805745126279,20771693325828805260029317691022216,1263255766827695813455123735332400299154313,2287990064064126699560773688202,170159439808130008918718502450570795915,20771713134078359645741539391249292,49419181304460119751944410932080255220971338924349734971153293,51427804813938046750243240525386918740979439503844303055887246,11419337350230544132452161086716098850059623311,19960188945995473601993537226611600,170161874024132473169311512465705343889,20690345782161990500268675421772690,20771713129249887617084895658843027,169495718355110817908169312556040395668,305893211316812857969810325,20771515041914655912825602703170454,2307778970805146310165848202135,92816460988539429087851021854347160697383918836632,170160494612300656796809917192545835929,170159439827960019137803204015561710490,162184964348595311136352829652300798875,286549217611358073763208092,281711300147112576219421597,1393953442473603002983023349422197451856799,170161711735163216163099975303332436896,1339503607898256465980607828028673109072801,170161873865676142385344647483755404194,18824344281917986249016218195139491,1393946130421413299056401496449946241276836,20689900071762413954201218023496613,154205539436351162574620808029862173606,170161873746816973651933073543383554983,1225140153967384181483326151516534389676968,20771693327044077426245819806063538,11419370057219071041445026778682922116327480299,20771544752475156040105426369190893,1393966072005901163907045181970795875605495,308308849310788272138165240,162184964348604983133475821400557951994,766340949726839567986589208460694009753502353064369150,11419359170842272429947411814281577338570087423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2559863749390185096127157934498638783697284104188348942670731009013683168112415392142650324341666678528078001650301904036920191082988274194370812914603090442226675291311326120558912434358470273662564271301607079378073740091492760808500382181983687054301598641879982679419749444969005418859460785138242667914563310641289382464449913725351682847279836372386322490741320234581940008125479229023482759037440827298988597612384109214002726541010658035977338793733736212609011707531638431886915065121692506857495296148134106813556803044785004655888208700750511413508857697828945199823139860381680096289011885008944570284060313008450417270203881597315429837967959014234101931181758485684270789180080339509066237351384069249274444609058878930526922872443358939705901342632435547721979599738310492522107945694110449065761722190402636086969458968797527778334684209924932306314028343517947977564375079317096896312991387085598172391305553136684471170704040611269373128725697420423640975591198360667683673435245998921829074091688468683715110724012583919535033052861739090744185166130321260021926235720063832294736298555885354957014679863374219933643114227968061399702695891524421027286917421889927649289560699988860413905753273693160689450280412705213273022265071777471579802716061676795921073894618150677887853362127038011072135156715174340466148069869208369359005539475492087436805761864972001078443914539695683944451426427241563251959710973698478835730319380725956075104514930482047780787317633909917552386156463414222644086738173327619737944860378598309009853301086184317009528019376488740082154588128313231738966258807245431268986661623596156162304171798728797863957686201868515694296547863869856250409069336677489289401865363751672902689116215941118943157132332895232685577678963781935865907744122989985561372821759681114728662134321505178545873998449498073437289570175106377243615692254949745298811702433053864066310286697438047110090155464350421293085721049838632106971675689259249257550946265052933696492942005731898224765532772987859655306367505118001068012336853131624751686188520795280389162374014660985247880592084913188754346570750302920995686827073339908369237944817062026111664733669636451227321114277636106862659871398954261140622479430205566284126173377949400213929341893162898112812442674391554789497302629304006557209168079340120914982878210780958406575141673990200080959245913754337002433231888404524621163329254117602233503460298631111642282876503468636428221751671239366680982033913334544416010815401022160804308144871761254142115051669142780910951886731503123581757028852331129473659061098968337806094243440274761776574478680194534358743436270591854398295982412863512214875305441648143716189792342113702674314500420169727015081583524008734721147806028736244838593606560097139525013385351372602861624918069766988025970078883146312717447015404774413996713255048102308944267989447011917746768551896668688793178748800827352173715574076805008452448401074583373263248533694405075356439946785246268985881945763119434730639605792866139354955833411377880436574021348167267082475113876532038770205104514942394903864342273662166953455846695824650683480296016238784271888976024411436117154087529397415224623678382045036337434080714051076214424570536910174218313593759901962194454911862457269257333203714912701622449336402451669979939089477437952688604761448648870999777816569242680616025450347658653480674778571672714755855313707534500405334124133624930507009749900902309281683300)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [285340734711847585269062691,736405378715180387499745219935276788121365545387629852,1328616569487384284585354351132468401577249,20528096412484591299289254939401510,162184396351992309980552045510449241399,305894244352561382026779960,93547479214702095701487940485924561581356086631740,7847047706192855246726564870192091232507022599640919219524,6277859087005211790352651871101639855940705780791615331831,20528066698292148318465761070980600,28272990846014676004722621874364221043878165047890509324335606615269350909,658851136813395502709181678700603680759295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1128662276686177408126717364810790565542749352452893278780239458798053787805286975329964453324654180582609871964712485585930784734282353225511305857823974782861960867214917398883321991438150586348297571962240825522707070714589685179846263430476551774948903087062676890530163221158690750099783927096091193210957979104147518914255519706487386573341299862329569019824860461737353407002705284406101325613487739754906383225431033193681105626539759018757428753946573306585408452859999698326385082034129499876096413968705972690897903471434347166654265838708075291383600648275669243147658835055565783426354049266385120805230361105266688192029254055396399312145306596847118532388283772714224254642167891407852833682338417371421919375570550695833726233373381044603289342842747938511055387365525986493928568016509669614156187163195829517927834604652644775496072996269520434325284368728558518814443924726976043010346105667451923656246274589720109408669663247236033604920368940127762541301250401502788200724351479302049726023058012161311066138086456872196112063093786775578827220088118027747730023799746610192643295181736361304201548680645922838605775129399997451030081904548075072735654921212038954746877514733223324811912379739630853675457775757489226480830629908895992142499622785572148422402536876145329400955179471376374198610979417218989628094159865113080883879003706794808260014797903557825305547129733007277212905171359678044485828636605831930710300352901938280139695831450211872488137662822211780156984332706177197419084719615170301588018931794810571620740082088720350675209854900851462626753901001785749994221894306909420317692519416303047441053137836818989278602614568809016630068650975047987758135257861751450780734095838305447252636319906432810112567752518269426274326313081530497808442981785677374227118754583309636776045541287787082828358809935231785782830390308767195212325653243234480507937028611603434241444500328926091628185898486303154070198012116830541143044070407304541330384261514969686424365186873310767677350474815475855041279549092483880274543668174069183052539075040245674830593482452133159981119174405990996827554344463740661948399634704986107476523355215106398479649134563509300672051141744531704313407573284615819675692822178847559267660997344871143838924619574877847658483097422381210014204524515175042874067961921668417872272453085729206944725265953764760186309944855443691505837354826567650893449046515375310183075348140304619369992933158118190775301735079950673297627356249834773328696864540031416635644700565660952465825731840799438267469803948061136414302280067688612592769146623778873441706439250636009645122003404513176670871545242457755991696726212036315722220918045385921156699012724980533730726532926199079403216554350042186086012302362233805869891332972694180288256246904705847102726356662894284146537695971970400784)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [766340218976020902535130106615853157991975226703257214,766338026723564906180752801088597147465562241182408319,20528284579370858311422366136999553,6277787238123085145027550285900032848753829554969537584826,6277787238123085145027551097295452197963476934851518963455,6277787238123085145027550285880171404249771523413143625717,19428586284220591916976721161532366391714358432442986374857562897536216156968817434623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 20957232396622741581226169605103958980609038596294826279922284489308099579897719769622674504223511206051055526851684638620859334309189036905744741715883946361603221849823618700537194869200542222634364922924130856780147303680328634927534232263508290577819539528715282744057011123760529571170958769145097318253538220734444690390411818724194443431447849333543140649260339434846743958518460552116301037045275119100071178592979459423235908814230639307416718074931508957597836946447380290022373350793179087624828294874606239146099276546765724832829002457817558588878756494275562575672424375245676723745637882027241030236400047215317303532585228114159495861861522773863138373228152126240937241882777090240734193665969967503315756923073240171584353464063716858845467473149104466574911664538004784472316606872327706023031186128656884396648200726865481468722820634537504481905895189459327387277259120656565047694107392052311605290700252805646407358642790536131213165980850476593063791305812637712656478936645047437649185399688646331290009802865353556741094620883985706933263762595511749129683424516257053505996285851783737874275637644386376224168868701809463281376421600862808927937138253104201401328233836538150258435683712304525645324347759199659220693868409612849280426184833903498412358578975353693011947491000345178195362449951972776731799328276585056327521197798663454563372374620071453388652906888092483834752175084267644028120793872673277713492526691654648086833168042325825445782598802978124513402563620547424262214805168940647833570446565365974495209102204839550050737512620565528569419735563469904408718080132477205141977584338220560791202969779782628641495193712409986389525697469774674106487054524224709146002710568861741887432070467837269403578314091486184409977599593023027563570535253634152915051639984694984706296561461285161696936750805671999019208322809114669620149948180860339537673469244150926494428847912701379224334064684326789417560224467544668348806849526752663966726983142935686307765230636316265295287372705291273654363323849964978494458894073199422163611002109968359040574745005649403975709057518945789116533311860751855340617553624437504679015973766285193521433499876333341793980013215931261482863780750863889342844654218923493884853423996563261954228515352583322105092102441597013219765716356746324495513386075203315307608670603163481077919336602178114638815168608352148810799853843131186098975315670857227316991184052159391682399942175056160374154933759604027238973954383038423307980411987438340926824810860126303479838054114347266192629528910800576307807699778352165149324439809108918728773983108603530597294541788059135883761079712723880066913506349976697758498225718291180787625439049371859455452542432778347670531261357826891110911655870598216)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766331449966196917117620884506856860293857291107999994,231611678348467419356278026546315376393831027833938391071165841325975789805928,3451282942601202759546986523035026939348576551590174453089099013988791,51428270671627459772346792611336341674507951146716820135125462,20771653688777957302945803094794711,1897368294355521229216796570071388930610684411056618523305502814564144950381879807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15741533709439259170642305008114958895265341196518438284513304656295851472967840842891177545908351554161382998532753445099986481774681308922800212714405827863038668806048566435647051302427980400391435150391073187417083523443661766990439924922643855943549937015785226366043100519415486639792780887330801765294096654659417368415213580334760122006911311900873533118818769676001900686259917851978395529323283427985280153161847865063352211036767854020504373889289782227586781628970480143943107653252286193595136630471572618379317946382189273532546641031310932775102208253117332569422295412026836375497452480968211302043425515392850825669544628995976460578818663715834682472291099861336225809770276720112453026197046109490630370084907146576726484645044172547577936528284700148618254908052789515476939337638453223821281492804303787723844350906313667403099382043290498328680174552885805380336740985598993510056957350638230962118138437431103464474805264150328418912543452022120407615856020893607003481861287038533897553660067719410768094392564790693869627073157302516818658680612114164083817989654760300739790044526988442311964996373621801254611234043819428027531293552612162402848453765601941968397588502008522463285975315650200314743695593013320701062514308852118215701494461945019905612568797162105627383272590044140957549032422479022287603852681856886083656350957051589175953596893282254705430446822785540390921805084521432188603015173839297303039029336694388381704071083619023064525527269186880410565229154499068373496867799042602490751984206237371451824485168037350238708400887411377841360674553876023140104097625056089058019611738182372652518116096104844229465382083093686270080523110289852411331752811113749578191383869215424295159343358173590424793311942508114136707832154506235066140777222997473643012654656149916669442681368983952737039315086468595945715833187162802222429659359458019333316296275010646626045215016132231224260414386919310619081813806117600004500413338150263118397224173307129873753951479034869486863792334980355336253832063113242920827359554552008887585218523615787117975563028438915444623367120931825072061547144208479693764224984219495876044569551925171617187758473446933949625460825828024350600807038310175044129481397162478054861807104307213781228276459887638770838498082465687481069908380005207833053856474347135989298600637283308063316469887010622127593603041046350049736564791853638469467738222370170228430041101116720122875881816101232661675486852108115906525748255169203358904380136538229654647724192605259505651592309330946258650312648343245681131516492681750997590977908773165621470053954760724739324243901749534807574083206725253077570736071688120615101162786255194568966624883275571247254888945505434188878407467438842313186724091799985986493234847679869)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93544669304471533145245804323103394870407560864607,421299990798270513228900774274571864864237149417100855598967595882,3451248393634192015554960528378808371110520410615323034787502892688238,3451282942601202759546986522980562485942861499640128212083079677518715,421299187329248383733763003293525694084821960257715135799371408284,6277847114749174184928671676066411445393177630804584178662,20771653682733328457010450182972392,20771713137714434317628563421668329,4697654128797968793422772106687747510680061134059401784438615822230336220920242239747901311624932685796615167]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 8417188135045864006009471870232907600227047329353934571070204100637306507653954137445550584431544434663120046070156718927534794967969868555881854474007973582581013493568452932732262504900834957849091117229536551476393823020534329840366351216592606660441171512259707792516438225411250369982363196598902703760475754312268951815604920575488332292489293949733839218719948468877070572180475883956581246631227811358662073040836949575640290204555187618943534103071460774001770467315003709995982507156385838294450013853366865540009721051433647070660590886507666077025914585837274164741355083521193172397692423374952198110769922707161186478300761486436348965832511512251426192982358487306449844593914465337397969330717144083323236630038484055041185455287747652196680835561084556282468186077278487675058715550390564291379970545780545372234552762023752504139027228719791752567021133089823717927444703589379044076520361295901326285734226321850684466757722707927180093159419871423109638837945004067521578391877732204538295543147079516992946903474632485476321197439698600450015821101761340569273579148410366526949482421933828028116870690175627133495520097485703897329833675501392843914169984798322927179582512662098489711197349548579712659339667058254331418135515848455289872379022777910001788604165204561668292004945524384798587846006688872685912770165360928618309645149344963470717707968787501180849846440681929594503914653220141505765833206848410807318471954893159249958774577925479887888815821050183858005959526757586938441371494787295572813532720573121236927584050527661793846343856293588909232962867059419070983819785297878731430079834200600075165963942847523325404948230301719065715825125451422020764100901811430843692617127922172239480056421284190143173604785653632311146645240906807003833992987995775573745413912392911807199521709948753916559087106441761017295905130615711220965562298919373026680318999945823224520721629725320298074649192130019990083034017268387548860021332466927858911899308399646838398235390095346938145605481489131704471809079924464121626883754046191351158194923876016535902863826434209156201908699072779885253897680748657165201725168970107325526185063524259402614867880386541564060257574299941153614881870198096456782963311319612400299734757674196217463975810075307668659479496798571463109284251324362551964819852645100872885400397431096617092073177158316282936251566270296898709153241410821109208133719237577881694367220000535775788216731055955041766791806909016245282197874508971324676871254480717529329337878589495284536009361729606270845905534964187831664244443879448012087491032469290238782176685432140699006267395725739818199440405818076177334749239009924200949920002926491334501555777056073233978999665431387786123439347653511177316868338533276999913223881104)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1393924196131103234667268459724399227348404]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 437 s10 9216 (Replay.Compact.unpack 437 9216 1772044179033224949757952112166829532523120933899482670675990631622131458727050234697954746107615105508486191475722875294974658150014297501747954519658756392468998678520004281618899533291460794980890193600006873023027429812455248551431006195960927882499189427589090706126400194320028894637308320889728787319030798265401951990685290104898883300377387946325114834417363784779842030222409928336420231739926158354830236972834798356812673814226890426788642671937791806773695382919313321879294972542597082820164417634153118284910594753472822533645693787569336221315719464205369240816979618018746099668285124748435607324010002358137664840127798513461982080792585767559497722720764803624023702496610570959380882844478276898543704191647878570875174032431712500258481000841485347721204811423217140648439100339367142909171612467115308622823503377530566278710087201860204036637523860906027877976592117235997555569982269581221198457091899491572003026720194299736654158013228645883842884195465112399799497033244166431826546896220392670269233421851265844755226378864251325843985070057406476157161307379472842354651389819943998678913021181137212137556300586093442204833966866854101917616265904938107302737467605331689223595592387910356223011373271031252950581174924805531064365992738603973817847927724102361422091758319366408360826786629770552422183322301462621592952621042575305518285318433361381842134065918374852746193436820819024840167372450699025481547104823858437090582136400466136716823464067832588370162085133444040504504401183637659002676997266468482930369712377149341417329278177998214530216971317004298382609868319222699217143011505781010915577416137821713885256651404469451576470873078347734420291934146566705116232680487574720089822492824898911443529893721781890570604060451765207291633126167008833341255846049886697862321286108544226677293022354270386294232957518191525374231242947220219200763612528303872127674284754162671321535213673410493092242090393584929182762198236788476424587190599792391440051167148599102552078308028056958733120913337577747449431314858014830967043131751225786306931700180972923052594294703311476241768299067978602537865187514686244756929291631995082834267932739266138007643458116238954252947808072833381046990065557658310466503189740146453343669945199665154384574694186447621518347684102609956015755920698611753095009103433793799805)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064888411793728475705737766105973620021813786619936768 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9652
  rw [show get s11 9652 = 115792089237316195430743064888411793728475705737766105973620021813786619936768 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430743064888411793728475705737766105973620021813786619936768 : Nat).testBit i → i=45 ∨ i=53 ∨ i=58 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064888411793728475705737766105973620021813786619936768 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064888411793728475705737766105973620021813786619936768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064888411793728475705737766105973620021813786619936768 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=58 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
