import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))))
def RootsLLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLL
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))))
def RootsLLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRL
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892)))) (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558))) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))))))
def RootsLLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLL
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 6346382602072256233604))))) (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)) (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 18143082831885)))) (.fork (.fork (leaf 26939175854093) (.fork (leaf 44531361898509) (leaf 18143082831881))) (.fork (leaf 26939175854089) (.fork (leaf 44531361898505) (leaf 44532435656719))))) (.fork (.fork (.fork (leaf 44533509398543) (leaf 18143082815497)) (.fork (leaf 26939175837705) (.fork (leaf 44531361882121) (leaf 26940249612301)))) (.fork (.fork (leaf 44532435656717) (.fork (leaf 44533509398541) (leaf 26940249612297))) (.fork (leaf 44532435656713) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))))))
def RootsLLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRL
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 88520417992845) (leaf 97316511015053))) (.fork (leaf 114908697059469) (.fork (leaf 88520417992841) (leaf 97316511015049))))) (.fork (.fork (.fork (leaf 114908697059465) (.fork (leaf 97317584773263) (leaf 114909770817679))) (.fork (leaf 114910844559503) (.fork (leaf 88520417976457) (leaf 97316510998665)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 97317584773261) (leaf 114909770817677))) (.fork (leaf 114910844559501) (.fork (leaf 97317584773257) (leaf 114909770817673))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 114910844690577)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (leaf 1204243) (.fork (leaf 12645793161219) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 28038955950083) (leaf 45631141994499)) (.fork (leaf 14844950634499) (.fork (leaf 28039090167811) (leaf 45631276212227)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 82814444134824463330082835))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043))))))
def RootsLLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLL
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 98416425328771) (.fork (leaf 116008611373187) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 15944596496403) (.fork (leaf 29138736029715) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 46732801122323) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 83418980840616371656237060))) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))))
def RootsLLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRL
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))) (.fork (.fork (leaf 7822230218758660702340) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 30238247673875))))) (.fork (.fork (.fork (leaf 47830433718291) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 30238650327059)))) (.fork (.fork (leaf 47830836371475) (.fork (leaf 47832446984211) (leaf 47832447049751))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84023517546408279848181766) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 6715326495144419672198)) (.fork (leaf 7895918115861830975622) (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)))) (.fork (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 48929945346069))))))
def RootsLLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLL
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18143619768329) (leaf 31338296188951)) (.fork (leaf 48930482233367) (.fork (leaf 31337759301641) (leaf 48929945346057)))) (.fork (.fork (leaf 48932092846103) (.fork (leaf 18143619751945) (leaf 31338296188949))) (.fork (leaf 48930482233365) (.fork (leaf 31337759285257) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48930482233353)) (.fork (leaf 48932092911641) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 88520954929289) (leaf 101715631349911)))) (.fork (.fork (leaf 119307817394327) (.fork (leaf 101715094462601) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 88520954912905) (leaf 101715631349909))))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 101715631349897)))) (.fork (.fork (leaf 119307817394313) (.fork (leaf 119309428072601) (leaf 119309428007049))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651))) (.fork (leaf 50029725442067) (.fork (leaf 50031738724379) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 50029859659795) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (leaf 85231410240267290920763402) (.fork (leaf 85232590831888008332066826) (leaf 85232590957989897477251082)))) (.fork (.fork (leaf 85232590957988797898440714) (.fork (leaf 85232590957989897410068490) (leaf 87421711769747))) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120407060603027) (leaf 120409073885339)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (leaf 120409073868947) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (leaf 8043618172539944263818) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))))) (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 18143888236557) (.fork (leaf 33537319477275) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))
def RootsLLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLL
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18143888187405) (leaf 33537319477269)) (.fork (leaf 51129505521685) (.fork (leaf 51129505521677) (leaf 51131384602653)))) (.fork (.fork (leaf 33537050976269) (.fork (leaf 51129237020685) (leaf 51131384569877))) (.fork (leaf 51131384569869) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 103914654638235) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 88521223348365) (leaf 103914654638229)))) (.fork (.fork (leaf 121506840682645) (.fork (leaf 103914654638221) (leaf 121506840682637))) (.fork (leaf 121508719763613) (.fork (leaf 103914386137229) (leaf 121506572181645))))) (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))))))
def RootsLLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRL
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 18144022421519) (.fork (leaf 34636831121431) (leaf 52229017165847)))) (.fork (.fork (leaf 52229017165839) (.fork (leaf 52231030448159) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 34636696838159) (.fork (leaf 52228882882575) (leaf 52231030431767)))) (.fork (.fork (leaf 52231030431759) (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494))) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572064459407374) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 88521357582479) (.fork (leaf 105014166282391) (leaf 122606352326807))) (.fork (leaf 105014166282383) (.fork (leaf 122606352326799) (leaf 122608365609119))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 105014031999119) (leaf 122606218043535))) (.fork (leaf 122608365592727) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))))
def RootsLLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLL
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (leaf 35736342749213) (.fork (leaf 53328528793629) (leaf 18144022437905))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 87045020344130017658339344)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 87046201075363972919820312) (leaf 87046201075363972919820304))) (.fork (leaf 87046201075363972919787536) (.fork (leaf 87046201075363972785569808) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 106113677910169)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (leaf 123708011454623) (.fork (leaf 88521223381137) (leaf 106113677893785))))))
def RootsLLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRL
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 7084274890716363292816) (.fork (leaf 8264866511433774596240) (leaf 8265006124671624773784))))) (.fork (.fork (.fork (leaf 8265006124671624773776) (.fork (leaf 8265006124671624741008) (leaf 8265006124671490523280))) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (leaf 28040029822979) (.fork (leaf 54428308889603) (leaf 23642117529603))) (.fork (leaf 28040164040707) (.fork (leaf 54428443107331) (leaf 28040432476163))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 98417364983939)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (leaf 124805778268291) (.fork (leaf 98417767637123) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (.fork (leaf 29139809902627) (leaf 55528088969251)))) (.fork (.fork (leaf 29140078338083) (.fork (leaf 55528357404707) (leaf 55528894275619))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))))
def RootsLLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLL
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 95119098552483)) (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043)))) (.fork (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526037914533249156) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 25841275035683) (.fork (leaf 30239321546787) (leaf 56627600613411)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 56628540153895))) (.fork (leaf 30239724199971) (.fork (leaf 56628003266595) (leaf 56628540137507))))))
def RootsLLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRL
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88858040197222780681601030)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952419553286)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (leaf 127004935774371) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005338427555) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 6715398561535624495238) (.fork (leaf 8486285992611741450374) (leaf 8486322021408760414342))) (.fork (leaf 8486322024707362447494) (.fork (leaf 8486322024707295297670) (leaf 1384489))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26940786663461) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31339370061863)))) (.fork (.fork (leaf 26940786663433) (.fork (leaf 57727649128487) (leaf 31338833174537))) (.fork (leaf 57728185999399) (.fork (leaf 57727112241161) (leaf 31339370061861))))) (.fork (.fork (.fork (leaf 26940786647049) (leaf 57727649128485)) (.fork (leaf 31338833158153) (.fork (leaf 57728185999397) (leaf 57727112224777)))) (.fork (.fork (leaf 31339370061833) (.fork (leaf 57728186064937) (leaf 57727649128457))) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))
def RootsLLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLL
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (leaf 101716705222823) (.fork (leaf 97318121824393) (leaf 128104984289447))))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 101716705222821) (leaf 97318121808009)))) (.fork (.fork (leaf 128104984289445) (.fork (leaf 101716168319113) (leaf 128105521160357))) (.fork (leaf 128104447385737) (.fork (leaf 101716705222793) (leaf 128105521225897))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58826892337187) (.fork (leaf 58827831877675) (leaf 32438747488291)))) (.fork (.fork (leaf 58827026554915) (.fork (leaf 58827831894059) (leaf 58827831861283))) (.fork (leaf 90067113590792198824411146) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267570048622602))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (leaf 102816082649251) (.fork (leaf 129204361715875) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 129205167022243) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 1417261) (.fork (leaf 26941055131685) (leaf 33538393350187))) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 33538124898341))))))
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
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941)))) (.fork (.fork (leaf 33538393350181) (.fork (leaf 26941055082509) (leaf 59926672416805))) (.fork (leaf 33538393350157) (.fork (leaf 59927477755949) (leaf 59926672416781))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 97318390292645))))))
def RootsLRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLL
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915728511147) (leaf 97318390292621)) (.fork (leaf 130304007577771) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (leaf 130303739125901) (.fork (leaf 103915728511141) (leaf 97318390243469))))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 103915728511117)) (.fork (leaf 130304812916909) (.fork (leaf 130304007577741) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 26941189349415)))) (.fork (.fork (leaf 34637904994347) (.fork (leaf 26941189349391) (leaf 61026184060971))) (.fork (leaf 34637904994343) (.fork (leaf 26941189316623) (leaf 61026184060967))))) (.fork (.fork (.fork (leaf 61027123601455) (leaf 61026184060943)) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 34637770711055) (.fork (leaf 61027123585063) (leaf 61026049777679))))))
def RootsLRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRL
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 97318524510375))) (.fork (leaf 105015240155307) (.fork (leaf 97318524510351) (leaf 131403519221931))))) (.fork (.fork (.fork (leaf 105015240155303) (leaf 97318524477583)) (.fork (leaf 131403519221927) (.fork (leaf 105015240155279) (leaf 131404458762415)))) (.fork (.fork (leaf 131403519221903) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 62125695688721))))))
def RootsLRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLL
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 35737416572945) (leaf 62126769446953))) (.fork (leaf 62125695639569) (.fork (leaf 62126769446929) (leaf 91880723694654925561987088))))) (.fork (.fork (.fork (leaf 91882494649641645491191848) (leaf 91882494582086001678942224)) (.fork (leaf 91882494649641645491191824) (.fork (leaf 91882494649641645491159056) (leaf 91882494649641645356941328)))) (.fork (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (leaf 132503030849709) (.fork (leaf 106114751783081) (leaf 97318524493969))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)))) (.fork (.fork (leaf 8855234388183685070992) (.fork (leaf 8855301943827497320592) (leaf 8855301943827497287824))) (.fork (leaf 8855301943827363070096) (.fork (leaf 1466419) (leaf 63225610018867))))))
def RootsLRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRL
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (.fork (leaf 63225878470707) (leaf 63225610002467)))) (.fork (.fork (leaf 63225610002451) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (leaf 92484965266054652776169490) (.fork (leaf 133602945179827) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (.fork (leaf 6863008549520194945170) (leaf 1482805))) (.fork (leaf 33538930286643) (.fork (leaf 31339638579237) (leaf 31339638579221))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 33538930286629) (leaf 33538930286613)))) (.fork (.fork (leaf 64325524332597) (.fork (leaf 31339638464533) (leaf 64325255864341))) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103916265447603))) (.fork (leaf 101716973740197) (.fork (leaf 101716973740181) (leaf 103915996995749))))))
def RootsLRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLL
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 103916265447589) (.fork (leaf 103916265447573) (leaf 134702859493557)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 134702591025317) (leaf 134702591025301))) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (leaf 34638441930803) (.fork (leaf 31339772796967) (leaf 31339772796951))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638441930791) (leaf 34638441930775)) (.fork (leaf 65425170178103) (.fork (leaf 31339772698647) (leaf 65424767508519)))) (.fork (.fork (leaf 65424767508503) (.fork (leaf 34638307680295) (leaf 34638307680279))) (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65425170161703))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 105015777091763) (.fork (leaf 101717107957927) (leaf 101717107957911))))))
def RootsLRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRL
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 135802505339063) (.fork (leaf 101717107859607) (leaf 135802102669479)))) (.fork (.fork (leaf 135802102669463) (.fork (leaf 105015642841255) (leaf 105015642841239))) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 31339772813353))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))) (.fork (leaf 94300641436780481776877608) (.fork (leaf 94300641436780481776877592) (leaf 94300641405253634983526424))))))
def RootsLRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLL
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94300641436780481776779288) (leaf 94300641436780481642561560)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 101717107875993) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 101716973658265)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 136901614182553))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024)) (.fork (leaf 9150449853405433594008) (.fork (leaf 9150418326558640242840) (leaf 9150449853405433495704)))) (.fork (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 34638710399027))) (.fork (leaf 34638710399003) (.fork (leaf 67624193466427) (leaf 33539064487963))))) (.fork (.fork (.fork (leaf 33539064422427) (leaf 67624059232299)) (.fork (leaf 67624059232283) (.fork (leaf 34638576115755) (leaf 34638576115739)))) (.fork (.fork (leaf 34638576050203) (.fork (leaf 67624193450027) (leaf 67624193450011))) (.fork (leaf 32439015923739) (.fork (leaf 67623924883483) (leaf 94902964506261946789871642))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)))) (.fork (.fork (leaf 105016045559987) (.fork (leaf 105016045559979) (leaf 105016045559963))) (.fork (leaf 138001528627387) (.fork (leaf 103916399648939) (leaf 103916399648923))))) (.fork (.fork (.fork (leaf 103916399583387) (.fork (leaf 138001394393259) (leaf 138001394393243))) (.fork (leaf 105015911276715) (.fork (leaf 105015911276699) (leaf 105015911211163)))) (.fork (.fork (leaf 138001528610987) (.fork (leaf 138001528610971) (leaf 102816351084699))) (.fork (leaf 138001260044443) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 35738222026781))) (.fork (leaf 68723839311931) (.fork (leaf 33539064504365) (leaf 33539064504349))))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 33538661785629))))))
def RootsLRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLL
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724)))) (.fork (.fork (leaf 95509714830349899919687708) (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836))) (.fork (leaf 95509714830349899516968988) (.fork (leaf 106115557187765) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 106115557187741) (leaf 139101174472891)) (.fork (leaf 103916399665325) (.fork (leaf 103916399665309) (leaf 139100906021045)))) (.fork (.fork (leaf 103916399599773) (.fork (leaf 139100906021037) (leaf 139100906021021))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 103915996946589) (leaf 139100905971885)))) (.fork (.fork (leaf 139100905971869) (.fork (leaf 139100905906333) (leaf 7084401006900703232156))) (.fork (leaf 9298023808194401697964) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412))))) (.fork (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))))
def RootsLRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRL
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576148527) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799))))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 96111964126363120197550110)) (.fork (leaf 96114251527134608856825886) (.fork (leaf 96114251527134608588390430) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015911309487)))) (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))) (.fork (.fork (leaf 9371810785588751548574) (.fork (leaf 9371810785588751483038) (leaf 9371810785588483047582))) (.fork (leaf 9371806279240076607646) (.fork (leaf 1581121) (leaf 35738356260913))))))
def RootsLRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLL
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356228145)) (.fork (leaf 35738356228129) (.fork (leaf 35738356162593) (leaf 70922862583857)))) (.fork (.fork (leaf 70922862583841) (.fork (leaf 35738222010417) (leaf 35738222010401))) (.fork (leaf 70922862567481) (.fork (leaf 35738221944865) (leaf 70922862567473))))) (.fork (.fork (.fork (leaf 70922862567457) (leaf 35737953509409)) (.fork (leaf 70922862534705) (.fork (leaf 70922862534689) (leaf 70922862469153)))) (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115691421881) (leaf 106115691421873)) (.fork (leaf 106115691421857) (.fork (leaf 141300197744829) (leaf 106115691389105)))) (.fork (.fork (leaf 106115691389089) (.fork (leaf 141300197744825) (leaf 106115691323553))) (.fork (leaf 141300197744817) (.fork (leaf 141300197744801) (leaf 106115557171377))))) (.fork (.fork (.fork (leaf 106115557171361) (leaf 141300197728441)) (.fork (leaf 106115557105825) (.fork (leaf 141300197728433) (leaf 141300197728417)))) (.fork (.fork (leaf 106115288670369) (.fork (leaf 141300197695665) (leaf 141300197695649))) (.fork (leaf 141300197630113) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))))))
def RootsLRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRL
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (leaf 55531042021381) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))))) (.fork (.fork (.fork (leaf 8412670172895966150788) (leaf 70)) (.fork (leaf 198) (.fork (leaf 5302198343) (leaf 5839069255)))) (.fork (.fork (leaf 6912811079) (.fork (leaf 4899528711) (leaf 5839118407))) (.fork (leaf 6912860231) (.fork (leaf 6912925767) (leaf 5839052807))))))
def RootsLRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLL
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (.fork (leaf 202) (leaf 5302231115)))) (.fork (.fork (leaf 6107537483) (.fork (leaf 7181279307) (leaf 5167996939))) (.fork (leaf 6107553867) (.fork (leaf 7181295691) (leaf 7181393995))))))
def RootsLRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRL
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6107521035) (leaf 7181262859)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779)))) (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698537163))) (.fork (leaf 15772278987) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (leaf 44535388921925) (.fork (leaf 51132727140427) (leaf 59928820162635)))) (.fork (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (.fork (leaf 121510062301387) (leaf 130306155323595)))) (.fork (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))))
def RootsLRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLL
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (leaf 53331750363153) (.fork (leaf 62127843385361) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461298454544)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672))) (.fork (leaf 8855446076609906933904) (.fork (leaf 1728595) (leaf 63227757764691))))) (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 63228026216531) (.fork (leaf 63227757748243) (leaf 63228026183699)))) (.fork (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 51133264076883) (leaf 48933972369477)))) (.fork (.fork (leaf 48933972369429) (.fork (leaf 51132995625029) (leaf 51132995624981))) (.fork (leaf 46734814781461) (.fork (leaf 51133264076869) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))) (.fork (leaf 119311307530437) (.fork (leaf 119311307530389) (leaf 121510330785989))))))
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
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 117112149942421)) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 134704738771093))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (leaf 48934106587207) (.fork (leaf 52232775721031) (leaf 65426915254343))))))
def RootsRLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLL
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641470535)) (.fork (leaf 47834326425623) (.fork (leaf 65427317907527) (leaf 52232641372183)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167))) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))))))
def RootsRLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRL
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (leaf 51133398278219) (.fork (leaf 67626206978123) (leaf 51133398212635))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232909905995) (leaf 67626341195851)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 67626072629275)))) (.fork (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (leaf 138003542139083) (.fork (leaf 121510733373595) (leaf 122610245066955))))) (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 51133398294557))))))
def RootsRLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLL
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605853) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 105181121531399715324264476) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)))) (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (leaf 69825498701915) (.fork (leaf 53332690034719) (leaf 69825498701911))))))
def RootsRLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRL
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451415) (.fork (leaf 52232909938719) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 105785658228184424395685918) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 123710025195735) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 70925010329693) (leaf 53332690051105))) (.fork (leaf 53332690018385) (.fork (leaf 70925010329689) (leaf 53332690018337))))) (.fork (.fork (.fork (leaf 70925010329681) (leaf 53332689952801)) (.fork (leaf 70925010329633) (.fork (leaf 53332555800657) (leaf 70925010313305)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 70925010313297) (leaf 53332555735073))) (.fork (leaf 70925010313249) (.fork (leaf 70925010280529) (leaf 53332287299617))))))
def RootsRLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLL
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70925010280481) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))) (.fork (leaf 123710025212113) (.fork (leaf 141302345490653) (leaf 123710025212065))))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 123710025179297) (.fork (leaf 141302345490641) (leaf 123710025113761)))) (.fork (.fork (leaf 141302345490593) (.fork (leaf 123709890961617) (leaf 141302345474265))) (.fork (leaf 123709890961569) (.fork (leaf 141302345474257) (leaf 123709890896033))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 123709622460577) (.fork (leaf 141302345441441) (leaf 141302345375905)))) (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 1859683) (leaf 63228831637603)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63229100089443)))) (.fork (.fork (leaf 63228831621155) (.fork (leaf 63229100056611) (leaf 106993846205060452603936802))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))))
def RootsRLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRL
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 59930430971973) (leaf 59930430971941)) (.fork (leaf 64328477483045) (.fork (leaf 57731139018789) (leaf 59930162274341)))) (.fork (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 134706081112293) (leaf 130307766132933))) (.fork (leaf 130307766132901) (.fork (leaf 134705812644037) (leaf 134705812644005))))) (.fork (.fork (.fork (leaf 128108474179749) (leaf 134706081079493)) (.fork (leaf 134706081079461) (.fork (leaf 130307497435301) (leaf 134705543946405)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))))
def RootsRLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLL
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 57731273482311)) (.fork (leaf 61029942616135) (.fork (leaf 65427989127239) (leaf 57731273252903)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 56631493189671) (leaf 65428391780423))) (.fork (leaf 61029808136231) (.fork (leaf 65427854647335) (leaf 108203214782563847118798886))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (leaf 135805189808295) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 57731273498665) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))) (.fork (.fork (leaf 9150666052579048063144) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (leaf 9150666052579047833768) (.fork (leaf 9150666052578913616040) (leaf 1925227))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930565173323)) (.fork (leaf 67627280851019) (.fork (leaf 59930564976683) (leaf 61030076801099)))) (.fork (.fork (leaf 67627415068747) (.fork (leaf 61030076604459) (leaf 58830516477995))) (.fork (leaf 67627146371115) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 138004750229707)))) (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165))))))
def RootsRLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLL
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 110016824881924623227781164) (leaf 132507057873125))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))) (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))))))
def RootsRLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRL
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856929895) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 69826438324327) (leaf 61030076833839))) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 110621361578709332299202606) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)))) (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 62129856913457)))) (.fork (.fork (leaf 70926084202577) (.fork (leaf 70926084202545) (leaf 62129856716849))) (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 62129722695729))))))
def RootsRLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLL
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 70926084186161)) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 70926084153393)))) (.fork (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192107185)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (leaf 141303419363537) (.fork (leaf 141303419363505) (leaf 132507191877809))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 132507057856689) (.fork (leaf 141303419347153) (leaf 141303419347121)))) (.fork (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 141303419314353))) (.fork (leaf 132506789224625) (.fork (leaf 141303419117745) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))) (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))))))
def RootsRLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRL
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (leaf 112434676557187076642734132) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))))))
def RootsRLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLL
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (leaf 113039213253971785714155574) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 9372063017957162926262)))) (.fork (.fork (leaf 2039929) (.fork (leaf 70926621139049) (leaf 70926621139033))) (.fork (leaf 70926621139001) (.fork (leaf 66528440295513) (leaf 66528440295481))))) (.fork (.fork (.fork (leaf 66528440164409) (leaf 70926621122665)) (.fork (leaf 66528305946681) (.fork (leaf 70926621024345) (leaf 70926621024313)))) (.fork (.fork (leaf 70926620893241) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))
def RootsRLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRL
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905775456441) (leaf 136905775325369))) (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 141303956283577))))) (.fork (.fork (.fork (leaf 136905641238745) (.fork (leaf 136905641238713) (leaf 136905641107641))) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 141303956054201)))) (.fork (.fork (leaf 136904835801273) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))))) (.fork (.fork (.fork (leaf 114248139091603012690067514) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371)))) (.fork (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))))))
def RootsRLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLL
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607277)) (.fork (leaf 70926889607261) (.fork (leaf 70926889607229) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 70926889558125))) (.fork (leaf 70926889558109) (.fork (leaf 70926889492573) (leaf 70926889492541))))) (.fork (.fork (.fork (leaf 70926889361469) (leaf 68727329366109)) (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768237) (leaf 141304224768221))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 141304224719085)))) (.fork (.fork (leaf 141304224719069) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 139104664527069))))) (.fork (.fork (.fork (leaf 139104664527037) (leaf 139104664395965)) (.fork (leaf 139104127525053) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 70927023825007))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023824991) (leaf 70927023792239)) (.fork (leaf 70927023792223) (.fork (leaf 70927023792191) (leaf 70927023726687)))) (.fork (.fork (leaf 70927023595583) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 69826975227999) (leaf 69826975227967))))) (.fork (.fork (.fork (leaf 69826975096895) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998))) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 141304358985919) (leaf 141304358953199))))))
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
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358953183) (leaf 141304358953151)) (.fork (leaf 141304358887647) (.fork (leaf 141304358887615) (leaf 141304358756543)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 140204310388959) (.fork (leaf 140204310388927) (leaf 140204310257855))))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))))))
def RootsRRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLL
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (leaf 70926084087873) (.fork (leaf 116061638510497148659695712) (leaf 116061638510497148659695680))) (.fork (leaf 116061638510497148659564608) (.fork (leaf 116061638510497148122693696) (leaf 116061638510494949099438144))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116061638501487749844697152) (leaf 141304359002361)) (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304359002305)))) (.fork (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358969537))) (.fork (leaf 141304358904033) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686305) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 9482770506747171700960))))))
def RootsRRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRL
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (.fork (leaf 9482770504547611443392) (leaf 9482761497348356702400)))) (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (.fork (leaf 3318163) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (.fork (leaf 3391749) (leaf 3416479))) (.fork (leaf 3424517) (.fork (leaf 3449251) (leaf 3457285))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3490053)) (.fork (leaf 3514795) (.fork (leaf 3522821) (leaf 3547567)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3211529))) (.fork (leaf 3227913) (.fork (leaf 3260681) (leaf 3293449))))) (.fork (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (.fork (leaf 3244301) (leaf 3260685)))) (.fork (.fork (leaf 3293453) (.fork (leaf 3326221) (leaf 3162383))) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3260687))))))
def RootsRRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLL
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293455) (leaf 3326223)) (.fork (leaf 3375377) (.fork (leaf 3408145) (leaf 3440913)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3490065) (leaf 3522833))) (.fork (leaf 3358995) (.fork (leaf 3391763) (leaf 3424531))))) (.fork (.fork (.fork (leaf 3473683) (leaf 3490067)) (.fork (leaf 3522835) (.fork (leaf 3178773) (leaf 3195157)))) (.fork (.fork (leaf 3227925) (.fork (leaf 3277077) (leaf 3293461))) (.fork (leaf 3326229) (.fork (leaf 3162391) (leaf 3211543))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3293463) (.fork (leaf 3326231) (leaf 3375385)))) (.fork (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3473689))) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3162395))))) (.fork (.fork (.fork (leaf 3195163) (leaf 3244315)) (.fork (leaf 3277083) (.fork (leaf 3293467) (leaf 3326235)))) (.fork (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925))) (.fork (leaf 3473693) (.fork (leaf 3490077) (leaf 3522845))))))
def RootsRRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRL
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (.fork (leaf 3473695) (leaf 3490079)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3178785) (leaf 3211553))) (.fork (leaf 3244321) (.fork (leaf 3277089) (leaf 3293473))))) (.fork (.fork (.fork (leaf 3326241) (.fork (leaf 3359011) (leaf 3391779))) (.fork (leaf 3424547) (.fork (leaf 3457315) (leaf 3522851)))) (.fork (.fork (leaf 3178789) (.fork (leaf 3195173) (leaf 3227941))) (.fork (leaf 3260709) (.fork (leaf 3309861) (leaf 3326245))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162407) (leaf 3211559)) (.fork (leaf 3227943) (.fork (leaf 3260711) (leaf 3309863)))) (.fork (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169))) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3506473))))) (.fork (.fork (.fork (leaf 3522857) (leaf 3162411)) (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3260715)))) (.fork (.fork (leaf 3309867) (.fork (leaf 3326251) (leaf 3375405))) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))))))
def RootsRRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLL
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3440943)))) (.fork (.fork (leaf 3457327) (.fork (leaf 3506479) (leaf 3522863))) (.fork (leaf 3178801) (.fork (leaf 3211569) (leaf 3244337))))) (.fork (.fork (.fork (leaf 3260721) (leaf 3309873)) (.fork (leaf 3326257) (.fork (leaf 3277107) (leaf 3375413)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))) (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3359031))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (.fork (leaf 3506487) (leaf 3522871)))) (.fork (.fork (leaf 3178809) (.fork (leaf 3211577) (leaf 3227961))) (.fork (leaf 3277113) (.fork (leaf 3309881) (leaf 3326265))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))) (.fork (.fork (leaf 3522875) (.fork (leaf 3178813) (leaf 3195197))) (.fork (leaf 3244349) (.fork (leaf 3277117) (leaf 3309885))))))
def RootsRRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRL
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326269) (leaf 3162431)) (.fork (leaf 3211583) (.fork (leaf 3244351) (leaf 3277119)))) (.fork (.fork (leaf 3309887) (.fork (leaf 3326271) (leaf 3350935))) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))))) (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3260741))) (.fork (leaf 3293509) (.fork (leaf 3342661) (leaf 3162439))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3408201) (.fork (leaf 3424585) (leaf 3457353))) (.fork (leaf 3490121) (.fork (leaf 3539273) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (leaf 3375437) (.fork (leaf 3391821) (leaf 3440973))) (.fork (leaf 3457357) (.fork (leaf 3490125) (leaf 3539277))))))
def RootsRRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLL
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3260753) (leaf 3293521)))) (.fork (.fork (leaf 3342673) (.fork (leaf 3162451) (leaf 3195219))) (.fork (leaf 3227987) (.fork (leaf 3277139) (leaf 3342675))))) (.fork (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3473749) (leaf 3490133)))) (.fork (.fork (leaf 3539285) (.fork (leaf 3359063) (leaf 3408215))) (.fork (leaf 3424599) (.fork (leaf 3473751) (leaf 3490135))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539287) (leaf 3178841)) (.fork (leaf 3211609) (.fork (leaf 3227993) (leaf 3277145)))) (.fork (.fork (leaf 3293529) (.fork (leaf 3342681) (leaf 3359067))) (.fork (leaf 3391835) (.fork (leaf 3440987) (leaf 3473755))))) (.fork (.fork (.fork (leaf 3490139) (leaf 3539291)) (.fork (leaf 3178845) (.fork (leaf 3195229) (leaf 3244381)))) (.fork (.fork (leaf 3277149) (.fork (leaf 3293533) (leaf 3342685))) (.fork (leaf 3162463) (.fork (leaf 3211615) (leaf 3244383))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457)))) (.fork (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761))) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297))))) (.fork (.fork (.fork (leaf 3162467) (.fork (leaf 3195235) (leaf 3228003))) (.fork (leaf 3309923) (.fork (leaf 3342691) (leaf 3375461)))) (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (leaf 3506533) (.fork (leaf 3539301) (leaf 3359079))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408231) (leaf 3424615)) (.fork (leaf 3457383) (.fork (leaf 3539303) (leaf 3178857)))) (.fork (.fork (leaf 3211625) (.fork (leaf 3228009) (leaf 3260777))) (.fork (leaf 3309929) (.fork (leaf 3342697) (leaf 3359083))))) (.fork (.fork (.fork (leaf 3391851) (leaf 3441003)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3178861)))) (.fork (.fork (leaf 3195245) (.fork (leaf 3244397) (leaf 3260781))) (.fork (leaf 3309933) (.fork (leaf 3342701) (leaf 3162479))))))
def RootsRRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLL
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241))) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3506545) (leaf 3539313)) (.fork (leaf 3359091) (.fork (leaf 3391859) (leaf 3424627)))) (.fork (.fork (leaf 3473779) (.fork (leaf 3539315) (leaf 3195253))) (.fork (leaf 3228021) (.fork (leaf 3277173) (leaf 3342709))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162487) (leaf 3211639)) (.fork (leaf 3228023) (.fork (leaf 3252619) (leaf 3277175)))) (.fork (.fork (leaf 3342711) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3309947)))) (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))))
def RootsRRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRL
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))) (.fork (leaf 3178881) (.fork (leaf 3211649) (leaf 3244417))))) (.fork (.fork (.fork (leaf 3277185) (leaf 3309953)) (.fork (leaf 3342721) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 1105931))) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (.fork (leaf 10470088732) (leaf 10603446279)))) (.fork (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11677319175))))) (.fork (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 12885426183))) (.fork (leaf 12886007872) (.fork (leaf 647175) (leaf 1695751))))))
def RootsRRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLL
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319))))) (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 647179) (.fork (leaf 1695755) (leaf 1138767))) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940))))))
def RootsRRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRL
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 85771570872336))) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 102264245534736) (.fork (leaf 105562780467216) (leaf 9664323600))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (leaf 85772107743256) (.fork (leaf 86871619387416) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 102264782405656)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))))))
def RootsRRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLL
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876)))) (.fork (.fork (leaf 92369446043676) (.fork (leaf 94568469331996) (leaf 95667980976156))) (.fork (leaf 98966515908636) (.fork (leaf 100066027552796) (leaf 102265050841116))))) (.fork (.fork (.fork (leaf 105563585773596) (leaf 10469629980)) (.fork (leaf 13892812828) (.fork (leaf 116558702215196) (leaf 123155772080156)))) (.fork (.fork (leaf 125354795368476) (.fork (leaf 131951865233436) (leaf 136349911810076))) (.fork (leaf 138548935098396) (.fork (leaf 139648446742556) (leaf 92369580261406))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568603549726) (leaf 95668115193886)) (.fork (leaf 98966650126366) (.fork (leaf 100066161770526) (leaf 102265185058846)))) (.fork (.fork (leaf 105563719991326) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 102265856147496) (.fork (leaf 105564391079976) (leaf 11274936360))))))
def RootsRRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRL
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (.fork (leaf 125355600674856) (leaf 131952670539816)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 102266124582956) (.fork (leaf 105564659515436) (leaf 11543371820))) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996)))) (.fork (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (leaf 138550008840236) (.fork (leaf 139649520484396) (leaf 98967723868206))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 105564793733166) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 100067638165556)) (.fork (leaf 102266661453876) (.fork (leaf 105565196386356) (leaf 12080242740)))) (.fork (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836))))))
def RootsRRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLL
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 102266795671606) (.fork (leaf 105565330604086) (leaf 12214460470)))) (.fork (.fork (leaf 13893025846) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (leaf 125356540198966) (.fork (leaf 131953610063926) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 105565599039546) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (leaf 131953878499386) (.fork (leaf 136351925076026) (leaf 138550948364346))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139650460008506) (leaf 12885549120)) (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 123158187999296)))) (.fork (.fork (leaf 125357211287616) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14227767375))))) (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (.fork (leaf 15301640271) (leaf 15302516836)))) (.fork (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391))) (.fork (leaf 16644694136) (.fork (leaf 16912449615) (leaf 16913129596))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 16] (by decide)), ⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 4] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 5, 33] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 34] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)), (m.upC 3 0 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 7, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [7, 11, 19] (by decide)), (m.upC 3 0 [7, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [7, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 36] (by decide)), (m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 0 [0, 20, 36] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 36] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩⟩, ⟨(m.upC 5 0 [7, 1, 21] (by decide)), ⟨(m.upC 5 0 [7, 1, 37] (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 13, 37] (by decide)), (m.upC 5 0 [7, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 21] (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 37] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩⟩, ⟨(m.upC 5 1 [1, 21, 37] (by decide)), ⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.sepC 7 (by decide)), ⟨(m.upC 7 0 [6, 5, 3] (by decide)), (m.upC 7 0 [6, 5, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [6, 5, 23] (by decide)), ⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 3, 15] (by decide))⟩⟩, ⟨(m.upC 7 0 [6, 3, 23] (by decide)), ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 23, 39] (by decide)), (m.upC 7 0 [5, 3, 15] (by decide))⟩, ⟨(m.upC 7 0 [5, 3, 23] (by decide)), ⟨(m.upC 7 0 [5, 3, 39] (by decide)), (m.upC 7 0 [5, 15, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)), ⟨(m.upC 7 0 [5, 23, 39] (by decide)), (m.upC 7 0 [3, 15, 23] (by decide))⟩⟩, ⟨(m.upC 7 0 [3, 15, 39] (by decide)), ⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 15] (by decide)), (m.upC 7 1 [6, 5, 23] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)), ⟨(m.upC 7 1 [6, 15, 23] (by decide)), (m.upC 7 1 [6, 15, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.upC 7 1 [5, 3, 15] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.upC 7 1 [5, 15, 23] (by decide)), (m.upC 7 1 [5, 15, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.upC 7 1 [3, 15, 23] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.upC 7 1 [15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [9, 0, 24] (by decide)), (m.upC 8 0 [9, 0, 40] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 0, 24] (by decide)), (m.upC 8 0 [10, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩, ⟨(m.upC 8 1 [9, 10, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 0, 24] (by decide)), ⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨(m.upC 9 0 [8, 11, 13] (by decide)), ⟨(m.upC 9 0 [8, 11, 25] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [8, 25, 41] (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), ⟨(m.upC 9 1 [8, 11, 25] (by decide)), (m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 25] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 8, 14] (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)), ⟨(m.upC 10 0 [8, 26, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 14, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 14] (by decide)), ⟨(m.upC 10 1 [11, 8, 26] (by decide)), (m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [8, 14, 26] (by decide)), ⟨(m.upC 10 1 [8, 14, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 27] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 27] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 27, 43] (by decide)), ⟨(m.upC 11 0 [3, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), ⟨(m.upC 11 1 [10, 15, 3] (by decide)), (m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)), ⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)), ⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.sepC 12 (by decide)), (m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)), ⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 8, 44] (by decide)), ⟨(m.upC 12 0 [13, 28, 44] (by decide)), (m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [14, 8, 44] (by decide)), ⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.upC 12 0 [8, 28, 44] (by decide))⟩⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)), (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), ⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 14, 28] (by decide)), ⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8, 28] (by decide)), ⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 9] (by decide))⟩, ⟨(m.upC 13 0 [12, 15, 5] (by decide)), ⟨(m.upC 13 0 [12, 15, 29] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 5, 29] (by decide)), ⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)), (m.upC 13 0 [15, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 45] (by decide)), ⟨(m.upC 13 0 [15, 5, 45] (by decide)), (m.upC 13 0 [15, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [9, 5, 29] (by decide)), ⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 0 [5, 29, 45] (by decide)), ⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 15, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)), ⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 15, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.upC 13 1 [15, 9, 5] (by decide)), (m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [15, 9, 45] (by decide)), ⟨(m.upC 13 1 [15, 5, 29] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [15, 29, 45] (by decide)), ⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), ⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)), (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)), ⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [15, 12, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), ⟨(m.upC 14 0 [15, 10, 30] (by decide)), (m.upC 14 0 [15, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [15, 6, 46] (by decide)), ⟨(m.upC 14 0 [15, 30, 46] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [12, 30, 46] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 30] (by decide)), ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [10, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [6, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩⟩, ⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [15, 12, 10] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 6] (by decide)), ⟨(m.upC 14 1 [15, 12, 30] (by decide)), (m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)), ⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [15, 6, 30] (by decide)), ⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.upC 14 1 [10, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [10, 30, 46] (by decide)), ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩, ⟨(m.upC 15 0 [14, 13, 31] (by decide)), ⟨(m.upC 15 0 [14, 13, 47] (by decide)), (m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 7, 31] (by decide)), ⟨(m.upC 15 0 [14, 7, 47] (by decide)), (m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩⟩, ⟨(m.upC 15 0 [13, 7, 31] (by decide)), ⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), ⟨(m.upC 15 0 [7, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)), ⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩⟩, ⟨(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide)), ⟨(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), ⟨(m.upC 15 1 [14, 11, 7] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 47] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)), ⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)), (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)), ⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)), (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 24, 0] (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 20, 0] (by decide))⟩⟩, ⟨(m.upC 16 0 [18, 24, 0] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 18, 0] (by decide)), ⟨(m.upC 16 1 [17, 20, 0] (by decide)), (m.upC 16 1 [17, 24, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 20, 0] (by decide)), (m.upC 16 1 [18, 24, 0] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 24, 0] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [16, 19, 21] (by decide)), ⟨(m.upC 17 0 [16, 19, 25] (by decide)), (m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)), ⟨(m.upC 17 0 [16, 21, 49] (by decide)), (m.upC 17 0 [16, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)), ⟨(m.upC 17 0 [25, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [16, 19, 21] (by decide))⟩, ⟨(m.upC 17 1 [16, 19, 25] (by decide)), ⟨(m.upC 17 1 [16, 19, 49] (by decide)), (m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)), ⟨(m.upC 17 1 [16, 25, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [21, 25, 1] (by decide)), ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 16, 22] (by decide)), ⟨(m.upC 18 0 [19, 16, 26] (by decide)), (m.upC 18 0 [19, 16, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [16, 22, 26] (by decide)), ⟨(m.upC 18 0 [16, 22, 50] (by decide)), (m.upC 18 0 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 16, 22] (by decide)), (m.upC 18 1 [19, 16, 26] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 16, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [16, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [16, 22, 50] (by decide)), ⟨(m.upC 18 1 [16, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 27] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [18, 23, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)), ⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 27, 51] (by decide)), ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 23, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩, ⟨(m.upC 19 0 [17, 27, 3] (by decide)), ⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [23, 27, 3] (by decide)), ⟨(m.upC 19 0 [23, 27, 51] (by decide)), (m.upC 19 0 [23, 3, 51] (by decide))⟩⟩, ⟨(m.upC 19 0 [27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)), ⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), ⟨(m.upC 19 1 [18, 23, 3] (by decide)), (m.upC 19 1 [18, 23, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)), (m.upC 19 1 [18, 27, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 3, 51] (by decide)), ⟨(m.upC 19 1 [17, 23, 27] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)), ⟨(m.upC 19 1 [17, 27, 3] (by decide)), (m.upC 19 1 [17, 27, 51] (by decide))⟩⟩, ⟨(m.upC 19 1 [17, 3, 51] (by decide)), ⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.sepC 20 (by decide)), ⟨(m.upC 20 0 [21, 22, 16] (by decide)), (m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)), (m.upC 20 0 [21, 16, 28] (by decide))⟩, ⟨(m.upC 20 0 [21, 16, 52] (by decide)), ⟨(m.upC 20 0 [21, 28, 52] (by decide)), (m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 0 [22, 16, 52] (by decide)), ⟨(m.upC 20 0 [22, 28, 52] (by decide)), (m.upC 20 0 [16, 28, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide)), ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 16] (by decide)), ⟨(m.upC 20 1 [21, 22, 28] (by decide)), (m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)), ⟨(m.upC 20 1 [21, 16, 52] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩⟩, ⟨(m.upC 20 1 [22, 16, 28] (by decide)), ⟨(m.upC 20 1 [22, 16, 52] (by decide)), (m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)), ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 23, 17] (by decide)), (m.upC 21 0 [20, 23, 29] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), ⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 5] (by decide)), ⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)), ⟨(m.upC 21 0 [23, 17, 5] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩⟩, ⟨(m.upC 21 0 [23, 29, 5] (by decide)), ⟨(m.upC 21 0 [23, 29, 53] (by decide)), (m.upC 21 0 [23, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), ⟨(m.upC 21 0 [29, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 53] (by decide)), ⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 5, 53] (by decide)), ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [23, 29, 53] (by decide)), ⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [23, 20, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 30] (by decide)), ⟨(m.upC 22 0 [23, 20, 6] (by decide)), (m.upC 22 0 [23, 20, 54] (by decide))⟩⟩, ⟨(m.upC 22 0 [23, 18, 30] (by decide)), ⟨(m.upC 22 0 [23, 18, 6] (by decide)), (m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 30, 54] (by decide)), (m.upC 22 0 [23, 6, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 30, 6] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩⟩, ⟨(m.upC 22 0 [18, 30, 6] (by decide)), ⟨(m.upC 22 0 [18, 30, 54] (by decide)), (m.upC 22 0 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 22 0 [30, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩⟩, ⟨(m.upC 22 1 [23, 20, 30] (by decide)), ⟨(m.upC 22 1 [23, 20, 6] (by decide)), (m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)), (m.upC 22 1 [23, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [23, 18, 54] (by decide)), ⟨(m.upC 22 1 [23, 30, 6] (by decide)), (m.upC 22 1 [23, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [23, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 19] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 21, 7] (by decide)), (m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 7] (by decide)), (m.upC 23 0 [22, 19, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 31, 7] (by decide)), ⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 7] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 55] (by decide)), ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)), ⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 0 [19, 7, 55] (by decide)), ⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 31, 7, 55] (by decide)), ⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)), ⟨(m.upC 23 1 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 21, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 21, 55] (by decide)), ⟨(m.upC 23 1 [22, 19, 31] (by decide)), (m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [22, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)), ⟨(m.upC 23 1 [21, 19, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), ⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)), (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)), ⟨(m.sepC 24 (by decide)), (m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)), (m.upC 24 0 [25, 16, 56] (by decide))⟩, ⟨(m.upC 24 0 [25, 8, 56] (by decide)), ⟨(m.upC 24 0 [26, 28, 56] (by decide)), (m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)), ⟨(m.upC 24 0 [28, 16, 56] (by decide)), (m.upC 24 0 [28, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)), ⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)), ⟨(m.upC 24 1 [25, 8, 56] (by decide)), (m.upC 24 1 [26, 28, 56] (by decide))⟩⟩, ⟨(m.upC 24 1 [26, 16, 56] (by decide)), ⟨(m.upC 24 1 [26, 8, 56] (by decide)), (m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide)), (m.sepC 25 (by decide))⟩⟩, ⟨(m.upC 25 0 [24, 27, 29] (by decide)), ⟨(m.upC 25 0 [24, 27, 17] (by decide)), (m.upC 25 0 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 25 0 [24, 29, 17] (by decide)), (m.upC 25 0 [24, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [27, 29, 57] (by decide)), ⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [27, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 0 [29, 17, 9] (by decide)), ⟨(m.upC 25 0 [29, 17, 57] (by decide)), (m.upC 25 0 [29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 27, 29] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 27, 17] (by decide)), ⟨(m.upC 25 1 [24, 27, 9] (by decide)), (m.upC 25 1 [24, 29, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [27, 29, 17] (by decide)), ⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)), ⟨(m.upC 25 1 [27, 17, 57] (by decide)), (m.upC 25 1 [27, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨(m.upC 26 0 [27, 24, 30] (by decide)), ⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 24, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 26 0 [27, 30, 18] (by decide)), (m.upC 26 0 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 0 [27, 30, 58] (by decide)), ⟨(m.upC 26 0 [27, 18, 10] (by decide)), (m.upC 26 0 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [27, 10, 58] (by decide)), ⟨(m.upC 26 0 [24, 30, 18] (by decide)), (m.upC 26 0 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.upC 26 0 [30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [30, 10, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [27, 24, 30] (by decide)), ⟨(m.upC 26 1 [27, 24, 18] (by decide)), (m.upC 26 1 [27, 24, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 58] (by decide)), ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), ⟨(m.upC 27 0 [26, 19, 59] (by decide)), (m.upC 27 0 [26, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)), (m.upC 27 0 [25, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 11, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 0 [19, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩, ⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)), ⟨(m.lowC 27 0 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)), ⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 24] (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 30, 12] (by decide)), ⟨(m.upC 28 0 [29, 30, 60] (by decide)), (m.upC 28 0 [29, 24, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [29, 20, 12] (by decide)), (m.upC 28 0 [29, 20, 60] (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 24, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [30, 20, 12] (by decide)), ⟨(m.upC 28 0 [30, 20, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [24, 20, 12] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), ⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)), (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 30, 24] (by decide)), ⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩⟩, ⟨(m.upC 28 1 [29, 30, 60] (by decide)), ⟨(m.upC 28 1 [29, 24, 20] (by decide)), (m.upC 28 1 [29, 24, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)), ⟨(m.upC 28 1 [29, 20, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [30, 24, 20] (by decide)), ⟨(m.upC 28 1 [30, 24, 12] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [30, 20, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)), ⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)), ⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [28, 31, 61] (by decide)), ⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 21, 61] (by decide)), ⟨(m.upC 29 0 [28, 13, 61] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)), (m.upC 29 0 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [21, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 0 [28, 31, 25, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨(m.lowC 29 0 [31, 25, 21, 13, 61] (by decide)), ⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 31, 61] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 21] (by decide)), ⟨(m.upC 29 1 [28, 25, 13] (by decide)), (m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)), ⟨(m.upC 29 1 [28, 21, 61] (by decide)), (m.upC 29 1 [28, 13, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [25, 13, 61] (by decide)), ⟨(m.upC 29 1 [21, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩, ⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)), ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)), ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [28, 26, 22] (by decide)), ⟨(m.upC 30 0 [28, 26, 14] (by decide)), (m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)), ⟨(m.upC 30 0 [28, 22, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [26, 22, 14] (by decide)), ⟨(m.upC 30 0 [26, 22, 62] (by decide)), (m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)), ⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)), ⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 28, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)), ⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [28, 22, 62] (by decide)), ⟨(m.upC 30 1 [28, 14, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [22, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)), ⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 27, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 27, 15] (by decide)), ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), ⟨(m.upC 31 0 [29, 27, 23] (by decide)), (m.upC 31 0 [29, 27, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 27, 63] (by decide)), ⟨(m.upC 31 0 [29, 23, 15] (by decide)), (m.upC 31 0 [29, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 15, 63] (by decide)), (m.upC 31 0 [27, 23, 15] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 63] (by decide)), ⟨(m.upC 31 0 [27, 15, 63] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29, 27] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 15] (by decide)), ⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 27, 15] (by decide)), ⟨(m.upC 31 1 [30, 27, 63] (by decide)), (m.upC 31 1 [30, 23, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 23, 63] (by decide)), ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27, 15] (by decide)), (m.upC 31 1 [29, 27, 63] (by decide))⟩, ⟨(m.upC 31 1 [29, 23, 15] (by decide)), ⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 23, 15] (by decide)), ⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.upC 31 1 [27, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 41, 49] (by decide)), ⟨(m.upC 33 0 [35, 41, 1] (by decide)), (m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [41, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 37, 41] (by decide)), ⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 37, 1] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.upC 33 1 [35, 49, 1] (by decide)), ⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)), ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.pinC 34 0 (by decide))⟩, ⟨(m.pinC 34 1 (by decide)), ⟨(m.upC 34 0 [35, 38] (by decide)), (m.upC 34 0 [35, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 50] (by decide)), ⟨(m.upC 34 0 [35, 2] (by decide)), (m.upC 34 0 [38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 50] (by decide)), ⟨(m.upC 34 0 [42, 50] (by decide)), (m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 38] (by decide)), ⟨(m.upC 34 1 [35, 42] (by decide)), (m.upC 34 1 [35, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 2] (by decide)), ⟨(m.upC 34 1 [38, 42] (by decide)), (m.upC 34 1 [38, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [42, 50] (by decide)), ⟨(m.upC 34 1 [42, 2] (by decide)), (m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), ⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 39] (by decide)), ⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), ⟨(m.upC 35 1 [34, 39, 43] (by decide)), (m.upC 35 1 [34, 39, 51] (by decide))⟩⟩, ⟨(m.upC 35 1 [34, 39, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 51] (by decide)), (m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.pinC 36 0 (by decide)), ⟨(m.pinC 36 1 (by decide)), (m.upC 36 0 [37, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 0 [37, 44] (by decide)), ⟨(m.upC 36 0 [37, 52] (by decide)), (m.upC 36 0 [37, 4] (by decide))⟩⟩, ⟨(m.upC 36 0 [38, 44] (by decide)), ⟨(m.upC 36 0 [38, 52] (by decide)), (m.upC 36 0 [44, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 36 0 [44, 4] (by decide)), (m.upC 36 0 [52, 4] (by decide))⟩, ⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)), ⟨(m.upC 36 1 [37, 38] (by decide)), (m.upC 36 1 [37, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 36 1 [37, 52] (by decide)), ⟨(m.upC 36 1 [37, 4] (by decide)), (m.upC 36 1 [38, 44] (by decide))⟩⟩, ⟨(m.upC 36 1 [38, 52] (by decide)), ⟨(m.upC 36 1 [44, 52] (by decide)), (m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 39, 45] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 33] (by decide)), ⟨(m.upC 37 1 [36, 39, 45] (by decide)), (m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)), ⟨(m.upC 37 1 [36, 33, 45] (by decide)), (m.upC 37 1 [36, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 1 [36, 33, 5] (by decide)), ⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩⟩, ⟨(m.upC 38 1 [36, 34, 46] (by decide)), ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 55] (by decide)), ⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)), ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩, ⟨(m.upC 39 0 [35, 47, 7] (by decide)), ⟨(m.upC 39 0 [35, 55, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), ⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [37, 47, 55] (by decide)), ⟨(m.upC 39 1 [37, 47, 7] (by decide)), (m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), ⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), ⟨(m.sepC 40 (by decide)), (m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)), (m.upC 40 0 [41, 56, 8] (by decide))⟩, ⟨(m.upC 40 0 [42, 44, 56] (by decide)), ⟨(m.upC 40 0 [42, 56, 8] (by decide)), (m.upC 40 0 [44, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)), ⟨(m.upC 40 1 [41, 42, 56] (by decide)), (m.upC 40 1 [41, 44, 56] (by decide))⟩⟩, ⟨(m.upC 40 1 [41, 56, 8] (by decide)), ⟨(m.upC 40 1 [42, 44, 56] (by decide)), (m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 43, 45] (by decide)), (m.upC 41 0 [40, 43, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)), ⟨(m.upC 41 0 [40, 45, 33] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [43, 45, 33] (by decide)), (m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)), ⟨(m.upC 41 0 [45, 33, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩⟩, ⟨(m.upC 41 1 [40, 43, 33] (by decide)), ⟨(m.upC 41 1 [40, 43, 9] (by decide)), (m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 33, 57] (by decide)), ⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [43, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [45, 33, 57] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨(m.upC 42 0 [43, 40, 34] (by decide)), ⟨(m.upC 42 0 [43, 46, 34] (by decide)), (m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 10] (by decide)), ⟨(m.upC 42 0 [46, 34, 58] (by decide)), (m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 34] (by decide))⟩⟩, ⟨(m.upC 42 1 [43, 46, 34] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 58] (by decide)), ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 59] (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 47, 35] (by decide)), ⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [47, 35, 59] (by decide)), ⟨(m.upC 43 0 [47, 35, 11] (by decide)), (m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 46, 36] (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 40, 36] (by decide)), ⟨(m.upC 44 0 [45, 36, 60] (by decide)), (m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩, ⟨(m.upC 44 0 [46, 36, 12] (by decide)), ⟨(m.upC 44 0 [40, 36, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 36, 60] (by decide)), ⟨(m.upC 44 1 [45, 36, 12] (by decide)), (m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)), (m.upC 44 1 [46, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 36, 12] (by decide)), ⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 61] (by decide))⟩⟩, ⟨(m.upC 45 0 [44, 47, 13] (by decide)), ⟨(m.upC 45 0 [44, 41, 61] (by decide)), (m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)), (m.upC 45 0 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 61] (by decide)), ⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)), ⟨(m.upC 45 0 [47, 61, 13] (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), ⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [44, 41, 61] (by decide)), (m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 37, 61] (by decide))⟩⟩, ⟨(m.upC 45 1 [41, 37, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩, ⟨(m.upC 46 0 [47, 44, 62] (by decide)), ⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 42, 62] (by decide)), ⟨(m.upC 46 0 [44, 42, 14] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)), (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)), ⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)), ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 62, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)), ⟨(m.upC 47 0 [46, 45, 63] (by decide)), (m.upC 47 0 [46, 45, 15] (by decide))⟩⟩, ⟨(m.upC 47 0 [46, 43, 39] (by decide)), ⟨(m.upC 47 0 [46, 43, 63] (by decide)), (m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 0 [46, 63, 15] (by decide)), ⟨(m.upC 47 0 [45, 43, 39] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)), ⟨(m.upC 47 0 [45, 39, 63] (by decide)), (m.upC 47 0 [45, 39, 15] (by decide))⟩⟩, ⟨(m.upC 47 0 [45, 63, 15] (by decide)), ⟨(m.upC 47 0 [43, 39, 63] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), ⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 15] (by decide)), ⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩⟩, ⟨(m.upC 47 1 [45, 43, 15] (by decide)), ⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 48 (by decide)), (m.upC 48 0 [49, 50, 56] (by decide))⟩, ⟨(m.upC 48 0 [49, 52, 56] (by decide)), ⟨(m.upC 48 0 [49, 56, 16] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 56, 16] (by decide)), ⟨(m.upC 48 0 [52, 56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50, 56] (by decide)), ⟨(m.upC 48 1 [49, 52, 56] (by decide)), (m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)), (m.upC 48 1 [50, 56, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 33] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 57, 17] (by decide)), ⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), ⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩, ⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.upC 49 1 [51, 53, 57] (by decide)), (m.upC 49 1 [51, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [51, 53, 17] (by decide)), ⟨(m.upC 49 1 [51, 57, 33] (by decide)), (m.upC 49 1 [51, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [53, 57, 17] (by decide)), ⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.upC 49 1 [57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), ⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩, ⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 34] (by decide)), ⟨(m.upC 50 0 [51, 58, 34] (by decide)), (m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 0 [54, 58, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [54, 34, 18] (by decide)), ⟨(m.upC 50 0 [58, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 58, 34] (by decide)), ⟨(m.upC 50 1 [51, 34, 18] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.upC 50 1 [54, 58, 34] (by decide)), (m.upC 50 1 [54, 34, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [58, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 19] (by decide)), ⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 55, 59] (by decide)), (m.upC 51 0 [49, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 55, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [55, 59, 19] (by decide)), ⟨(m.upC 51 0 [55, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)), (m.upC 51 1 [50, 49, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 49, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)), (m.upC 52 0 [53, 48, 36] (by decide))⟩, ⟨(m.upC 52 0 [53, 60, 36] (by decide)), ⟨(m.upC 52 0 [53, 36, 20] (by decide)), (m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)), ⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.upC 52 0 [48, 36, 20] (by decide))⟩⟩, ⟨(m.upC 52 0 [60, 36, 20] (by decide)), ⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)), (m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)), (m.upC 52 1 [53, 60, 36] (by decide))⟩, ⟨(m.upC 52 1 [53, 36, 20] (by decide)), ⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)), ⟨(m.upC 52 1 [48, 36, 20] (by decide)), (m.upC 52 1 [60, 36, 20] (by decide))⟩⟩, ⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 61] (by decide)), ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)), ⟨(m.upC 53 0 [55, 49, 37] (by decide)), (m.upC 53 0 [55, 49, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [55, 61, 37] (by decide)), ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)), (m.upC 53 1 [52, 55, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 49, 61] (by decide)), ⟨(m.upC 53 1 [52, 49, 21] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 61, 37] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [49, 37, 21] (by decide)), ⟨(m.upC 53 1 [61, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 0 [55, 52, 22] (by decide)), ⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)), ⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [52, 62, 22] (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 50, 62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)), (m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)), ⟨(m.upC 54 1 [55, 52, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)), ⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩, ⟨(m.sepC 55 (by decide)), ⟨(m.upC 55 0 [54, 53, 51] (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 63] (by decide)), ⟨(m.upC 55 0 [54, 51, 39] (by decide)), (m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [54, 63, 39] (by decide)), ⟨(m.upC 55 0 [54, 63, 23] (by decide)), (m.upC 55 0 [54, 39, 23] (by decide))⟩⟩, ⟨(m.upC 55 0 [53, 51, 63] (by decide)), ⟨(m.upC 55 0 [53, 51, 39] (by decide)), (m.upC 55 0 [53, 51, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 0 [53, 63, 39] (by decide)), (m.upC 55 0 [53, 63, 23] (by decide))⟩, ⟨(m.upC 55 0 [53, 39, 23] (by decide)), ⟨(m.upC 55 0 [51, 63, 39] (by decide)), (m.upC 55 0 [51, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), ⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 63] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 51, 23] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 63, 39] (by decide)), ⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 23] (by decide)), ⟨(m.upC 55 1 [53, 63, 39] (by decide)), (m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.upC 55 1 [51, 63, 23] (by decide))⟩⟩, ⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 56 0 (by decide)), ⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), ⟨(m.upC 56 0 [57, 48] (by decide)), (m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)), (m.upC 56 0 [58, 60] (by decide))⟩, ⟨(m.upC 56 0 [58, 48] (by decide)), ⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48] (by decide)), ⟨(m.upC 56 0 [60, 40] (by decide)), (m.upC 56 0 [60, 24] (by decide))⟩⟩, ⟨(m.upC 56 0 [48, 40] (by decide)), ⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), ⟨(m.upC 56 1 [57, 58] (by decide)), (m.upC 56 1 [57, 60] (by decide))⟩⟩, ⟨(m.upC 56 1 [57, 48] (by decide)), ⟨(m.upC 56 1 [57, 40] (by decide)), (m.upC 56 1 [57, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60] (by decide)), ⟨(m.upC 56 1 [58, 48] (by decide)), (m.upC 56 1 [58, 40] (by decide))⟩⟩, ⟨(m.upC 56 1 [58, 24] (by decide)), ⟨(m.upC 56 1 [60, 48] (by decide)), (m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)), (m.upC 56 1 [48, 40] (by decide))⟩, ⟨(m.upC 56 1 [48, 24] (by decide)), ⟨(m.upC 56 1 [40, 24] (by decide)), (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [56, 59, 61] (by decide)), (m.upC 57 0 [56, 59, 49] (by decide))⟩⟩, ⟨(m.upC 57 0 [56, 59, 41] (by decide)), ⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 49, 41] (by decide)), ⟨(m.upC 57 0 [56, 49, 25] (by decide)), (m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [59, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [56, 59, 61] (by decide)), (m.upC 57 1 [56, 59, 49] (by decide))⟩⟩, ⟨(m.upC 57 1 [56, 59, 41] (by decide)), ⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 49, 41] (by decide)), ⟨(m.upC 57 1 [56, 49, 25] (by decide)), (m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 56, 50] (by decide)), ⟨(m.upC 58 0 [59, 56, 42] (by decide)), (m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 26] (by decide)), ⟨(m.upC 58 0 [56, 50, 26] (by decide)), (m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 56, 62] (by decide)), (m.upC 58 1 [59, 56, 50] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 56, 42] (by decide)), ⟨(m.upC 58 1 [59, 56, 26] (by decide)), (m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 50, 26] (by decide)), ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 63, 51] (by decide)), (m.upC 59 0 [58, 63, 43] (by decide))⟩⟩, ⟨(m.upC 59 0 [58, 63, 27] (by decide)), ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [58, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [58, 43, 27] (by decide)), (m.upC 59 0 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 0 [57, 43, 27] (by decide)), ⟨(m.upC 59 0 [63, 51, 43] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [63, 43, 27] (by decide)), ⟨(m.upC 59 0 [51, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 51] (by decide)), ⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [57, 63, 51] (by decide)), ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [57, 51, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [63, 51, 43] (by decide)), ⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩, ⟨(m.upC 60 0 [61, 62, 56] (by decide)), ⟨(m.upC 60 0 [61, 56, 52] (by decide)), (m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)), ⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), ⟨(m.upC 60 0 [56, 52, 28] (by decide)), (m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 0 [61, 62, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 52] (by decide)), ⟨(m.upC 60 1 [61, 56, 44] (by decide)), (m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)), ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [56, 52, 28] (by decide)), ⟨(m.upC 60 1 [56, 44, 28] (by decide)), (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 53] (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 63, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 53, 29] (by decide)), ⟨(m.upC 61 0 [60, 45, 29] (by decide)), (m.upC 61 0 [63, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [63, 57, 45] (by decide)), ⟨(m.upC 61 0 [63, 53, 45] (by decide)), (m.upC 61 0 [63, 53, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [63, 45, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [53, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)), ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [63, 53, 29] (by decide)), ⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [57, 53, 29] (by decide)), (m.upC 61 1 [57, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [53, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), ⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [63, 60, 46] (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩, ⟨(m.upC 62 0 [63, 58, 46] (by decide)), ⟨(m.upC 62 0 [63, 58, 30] (by decide)), (m.upC 62 0 [63, 54, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 46, 30] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.upC 62 0 [60, 54, 30] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 46, 30] (by decide)), ⟨(m.upC 62 0 [58, 54, 46] (by decide)), (m.upC 62 0 [58, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [58, 46, 30] (by decide)), ⟨(m.upC 62 0 [54, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)), ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), ⟨(m.upC 62 1 [63, 60, 30] (by decide)), (m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 62 1 [63, 58, 46] (by decide)), (m.upC 62 1 [63, 58, 30] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 46] (by decide)), ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [58, 54, 46] (by decide)), ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [58, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)), ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩, ⟨(m.upC 63 0 [62, 61, 59] (by decide)), ⟨(m.upC 63 0 [62, 61, 55] (by decide)), (m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)), (m.upC 63 0 [62, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 47] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)), ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)), (m.upC 63 0 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [59, 55, 47] (by decide)), ⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)), ⟨(m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩⟩, ⟨(m.lowC 63 0 [62, 61, 59, 47, 31] (by decide)), ⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 55] (by decide)), ⟨(m.upC 63 1 [62, 61, 47] (by decide)), (m.upC 63 1 [62, 61, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)), ⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 47] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), ⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)), (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩⟩⟩, ⟨⟨(m.conC 5 (by decide)), ⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨(m.bitC 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 1 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)), (m.bitC 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 1 5 (by decide)), (m.conC 11 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨(m.bitC 3 2 (by decide)), ⟨(m.bitC 3 3 (by decide)), (m.bitC 3 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 5 (by decide)), (m.bitC 5 0 (by decide))⟩, ⟨(m.bitC 5 1 (by decide)), ⟨(m.bitC 5 2 (by decide)), (m.bitC 5 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 4 (by decide)), ⟨(m.bitC 5 5 (by decide)), (m.bitC 6 0 (by decide))⟩⟩, ⟨(m.bitC 6 1 (by decide)), ⟨(m.bitC 6 2 (by decide)), (m.bitC 6 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 6 4 (by decide)), (m.bitC 6 5 (by decide))⟩, ⟨(m.bitC 7 0 (by decide)), ⟨(m.bitC 7 1 (by decide)), (m.bitC 7 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 3 (by decide)), ⟨(m.bitC 7 4 (by decide)), (m.bitC 7 5 (by decide))⟩⟩, ⟨(m.bitC 8 0 (by decide)), ⟨(m.bitC 8 1 (by decide)), (m.bitC 8 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 8 3 (by decide)), (m.bitC 8 4 (by decide))⟩, ⟨(m.bitC 8 5 (by decide)), ⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 2 (by decide)), ⟨(m.bitC 9 3 (by decide)), (m.bitC 9 4 (by decide))⟩⟩, ⟨(m.bitC 9 5 (by decide)), ⟨(m.bitC 10 0 (by decide)), (m.bitC 10 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 10 2 (by decide)), (m.bitC 10 3 (by decide))⟩, ⟨(m.bitC 10 4 (by decide)), ⟨(m.bitC 10 5 (by decide)), (m.bitC 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 (by decide)), ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩, ⟨(m.bitC 11 4 (by decide)), ⟨(m.bitC 11 5 (by decide)), (m.bitC 12 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 (by decide)), (m.bitC 12 2 (by decide))⟩, ⟨(m.bitC 12 3 (by decide)), ⟨(m.bitC 12 4 (by decide)), (m.bitC 12 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 (by decide)), ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨(m.bitC 13 3 (by decide)), ⟨(m.bitC 13 4 (by decide)), (m.bitC 13 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩, ⟨(m.bitC 14 2 (by decide)), ⟨(m.bitC 14 3 (by decide)), (m.bitC 14 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 5 (by decide)), ⟨(m.bitC 15 0 (by decide)), (m.bitC 15 1 (by decide))⟩⟩, ⟨(m.bitC 15 2 (by decide)), ⟨(m.bitC 15 3 (by decide)), (m.bitC 15 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 15 5 (by decide)), ⟨(m.bitC 16 0 (by decide)), (m.bitC 16 1 (by decide))⟩⟩, ⟨(m.bitC 16 2 (by decide)), ⟨(m.bitC 16 3 (by decide)), (m.bitC 16 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 (by decide)), ⟨(m.bitC 17 1 (by decide)), (m.bitC 17 2 (by decide))⟩⟩, ⟨(m.bitC 17 3 (by decide)), ⟨(m.bitC 17 4 (by decide)), (m.bitC 17 5 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩, ⟨(m.bitC 18 2 (by decide)), ⟨(m.bitC 18 3 (by decide)), (m.bitC 18 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 5 (by decide)), ⟨(m.bitC 19 0 (by decide)), (m.bitC 19 1 (by decide))⟩⟩, ⟨(m.bitC 19 2 (by decide)), ⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 5 (by decide)), (m.bitC 20 0 (by decide))⟩, ⟨(m.bitC 20 1 (by decide)), ⟨(m.bitC 20 2 (by decide)), (m.bitC 20 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 4 (by decide)), ⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 (by decide)), ⟨(m.bitC 21 2 (by decide)), (m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 4 (by decide)), (m.bitC 21 5 (by decide))⟩, ⟨(m.bitC 22 0 (by decide)), ⟨(m.bitC 22 1 (by decide)), (m.bitC 22 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 3 (by decide)), ⟨(m.bitC 22 4 (by decide)), (m.bitC 22 5 (by decide))⟩⟩, ⟨(m.bitC 23 0 (by decide)), ⟨(m.bitC 23 1 (by decide)), (m.bitC 23 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 23 3 (by decide)), (m.bitC 23 4 (by decide))⟩, ⟨(m.bitC 23 5 (by decide)), ⟨(m.bitC 24 3 (by decide)), (m.bitC 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 (by decide)), ⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩⟩, ⟨(m.bitC 25 4 (by decide)), ⟨(m.bitC 25 5 (by decide)), (m.bitC 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 26 1 (by decide)), (m.bitC 26 2 (by decide))⟩, ⟨(m.bitC 26 3 (by decide)), ⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 27 0 (by decide)), ⟨(m.bitC 27 1 (by decide)), (m.bitC 27 2 (by decide))⟩⟩, ⟨(m.bitC 27 3 (by decide)), ⟨(m.bitC 27 4 (by decide)), (m.bitC 27 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 28 0 (by decide)), (m.bitC 28 1 (by decide))⟩, ⟨(m.bitC 28 2 (by decide)), ⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 28 5 (by decide)), ⟨(m.bitC 29 0 (by decide)), (m.bitC 29 1 (by decide))⟩⟩, ⟨(m.bitC 29 2 (by decide)), ⟨(m.bitC 29 3 (by decide)), (m.bitC 29 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 29 5 (by decide)), (m.bitC 30 0 (by decide))⟩, ⟨(m.bitC 30 1 (by decide)), ⟨(m.bitC 30 2 (by decide)), (m.bitC 30 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 4 (by decide)), ⟨(m.bitC 30 5 (by decide)), (m.conC 5 (by decide))⟩⟩, ⟨(m.bitC 31 0 (by decide)), ⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩, ⟨(m.bitC 31 5 (by decide)), ⟨(m.conC 11 (by decide)), (m.bitC 33 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 (by decide)), ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩, ⟨(m.bitC 33 4 (by decide)), ⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 34 1 (by decide)), (m.bitC 34 2 (by decide))⟩, ⟨(m.bitC 34 3 (by decide)), ⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 (by decide)), ⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩⟩, ⟨(m.bitC 35 4 (by decide)), ⟨(m.bitC 35 5 (by decide)), (m.bitC 36 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 (by decide)), (m.bitC 36 2 (by decide))⟩, ⟨(m.bitC 36 3 (by decide)), ⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 (by decide)), ⟨(m.bitC 37 1 (by decide)), (m.bitC 37 2 (by decide))⟩⟩, ⟨(m.bitC 37 3 (by decide)), ⟨(m.bitC 37 4 (by decide)), (m.bitC 37 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 39 0 (by decide)), (m.bitC 39 1 (by decide))⟩, ⟨(m.bitC 39 2 (by decide)), ⟨(m.bitC 39 3 (by decide)), (m.bitC 39 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 5 (by decide)), ⟨(m.bitC 40 0 (by decide)), (m.bitC 40 1 (by decide))⟩⟩, ⟨(m.bitC 40 2 (by decide)), ⟨(m.bitC 40 3 (by decide)), (m.bitC 40 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), ⟨(m.bitC 41 3 (by decide)), (m.bitC 41 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 5 (by decide)), ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨(m.bitC 42 2 (by decide)), ⟨(m.bitC 42 3 (by decide)), (m.bitC 42 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 42 5 (by decide)), (m.bitC 43 0 (by decide))⟩, ⟨(m.bitC 43 1 (by decide)), ⟨(m.bitC 43 2 (by decide)), (m.bitC 43 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 4 (by decide)), ⟨(m.bitC 43 5 (by decide)), (m.bitC 44 0 (by decide))⟩⟩, ⟨(m.bitC 44 1 (by decide)), ⟨(m.bitC 44 2 (by decide)), (m.bitC 44 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 44 4 (by decide)), (m.bitC 44 5 (by decide))⟩, ⟨(m.bitC 45 0 (by decide)), ⟨(m.bitC 45 1 (by decide)), (m.bitC 45 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 3 (by decide)), ⟨(m.bitC 45 4 (by decide)), (m.bitC 45 5 (by decide))⟩⟩, ⟨(m.bitC 46 0 (by decide)), ⟨(m.bitC 46 1 (by decide)), (m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 3 (by decide)), (m.bitC 46 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 46 5 (by decide)), (m.bitC 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 (by decide)), ⟨(m.bitC 47 2 (by decide)), (m.bitC 47 3 (by decide))⟩⟩, ⟨(m.bitC 47 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 (by decide)), ⟨(m.bitC 48 1 (by decide)), (m.bitC 48 2 (by decide))⟩⟩, ⟨(m.bitC 48 4 (by decide)), ⟨(m.bitC 48 5 (by decide)), (m.bitC 49 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 (by decide)), ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨(m.bitC 49 4 (by decide)), ⟨(m.bitC 49 5 (by decide)), (m.bitC 50 0 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 50 1 (by decide)), (m.bitC 50 2 (by decide))⟩, ⟨(m.bitC 50 3 (by decide)), ⟨(m.bitC 50 5 (by decide)), (m.bitC 51 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 (by decide)), ⟨(m.bitC 51 2 (by decide)), (m.bitC 51 3 (by decide))⟩⟩, ⟨(m.bitC 51 4 (by decide)), ⟨(m.bitC 51 5 (by decide)), (m.bitC 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 52 1 (by decide)), (m.bitC 52 2 (by decide))⟩, ⟨(m.bitC 52 3 (by decide)), ⟨(m.bitC 52 5 (by decide)), (m.bitC 53 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 (by decide)), ⟨(m.bitC 53 2 (by decide)), (m.bitC 53 3 (by decide))⟩⟩, ⟨(m.bitC 53 4 (by decide)), ⟨(m.bitC 53 5 (by decide)), (m.bitC 54 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩, ⟨(m.bitC 54 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 54 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 5 (by decide)), ⟨(m.bitC 55 0 (by decide)), (m.bitC 55 1 (by decide))⟩⟩, ⟨(m.bitC 55 2 (by decide)), ⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩, ⟨(m.bitC 56 0 (by decide)), ⟨(m.bitC 56 1 (by decide)), (m.bitC 56 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 56 3 (by decide)), ⟨(m.bitC 56 5 (by decide)), (m.bitC 57 1 (by decide))⟩⟩, ⟨(m.bitC 57 2 (by decide)), ⟨(m.bitC 57 3 (by decide)), (m.bitC 57 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 58 0 (by decide)), (m.bitC 58 1 (by decide))⟩, ⟨(m.bitC 58 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 58 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 5 (by decide)), ⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩⟩, ⟨(m.bitC 59 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 59 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 4 (by decide)), (m.bitC 59 5 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 60 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 (by decide)), ⟨(m.bitC 61 1 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨(m.bitC 61 2 (by decide)), ⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 62 1 (by decide)), (m.bitC 62 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 3 (by decide)), ⟨(m.bitC 62 4 (by decide)), (m.bitC 62 5 (by decide))⟩⟩, ⟨(m.bitC 63 0 (by decide)), ⟨(m.bitC 63 1 (by decide)), (m.bitC 63 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 63 3 (by decide)), (m.bitC 63 4 (by decide))⟩, ⟨(m.bitC 63 5 (by decide)), ⟨(m.unitC 32 0 (by decide)), (m.unitC 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 2 0 4 0 (by decide)), ⟨(m.pairC 2 0 4 1 (by decide)), (m.pairC 2 1 4 0 (by decide))⟩⟩, ⟨(m.pairC 2 1 4 1 (by decide)), ⟨(m.pairC 2 0 7 0 (by decide)), (m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)), (m.pairC 2 1 11 0 (by decide))⟩, ⟨(m.pairC 2 0 13 0 (by decide)), ⟨(m.pairC 2 1 13 0 (by decide)), (m.pairC 2 0 14 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 2 1 14 0 (by decide)), ⟨(m.pairC 2 0 19 0 (by decide)), (m.pairC 2 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 2 0 21 0 (by decide)), ⟨(m.pairC 2 1 21 0 (by decide)), (m.pairC 2 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 2 1 22 0 (by decide)), (m.pairC 2 0 25 0 (by decide))⟩, ⟨(m.pairC 2 1 25 0 (by decide)), ⟨(m.pairC 2 0 26 0 (by decide)), (m.pairC 2 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 2 0 28 0 (by decide)), ⟨(m.pairC 2 1 28 0 (by decide)), (m.pairC 2 0 31 0 (by decide))⟩⟩, ⟨(m.pairC 2 1 31 0 (by decide)), ⟨(m.pairC 2 0 38 0 (by decide)), (m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)), (m.pairC 2 1 38 1 (by decide))⟩, ⟨(m.pairC 2 0 41 0 (by decide)), ⟨(m.pairC 2 1 41 0 (by decide)), (m.pairC 2 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 2 1 47 0 (by decide)), ⟨(m.pairC 2 0 49 0 (by decide)), (m.pairC 2 1 49 0 (by decide))⟩⟩, ⟨(m.pairC 2 0 55 0 (by decide)), ⟨(m.pairC 2 1 55 0 (by decide)), (m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 2 1 59 0 (by decide)), (m.pairC 2 0 61 0 (by decide))⟩, ⟨(m.pairC 2 1 61 0 (by decide)), ⟨(m.pairC 2 0 62 0 (by decide)), (m.pairC 2 1 62 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 13 0 (by decide)), (m.pairC 4 1 13 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 14 0 (by decide)), (m.pairC 4 1 14 0 (by decide))⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 1 22 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 26 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 0 31 0 (by decide)), (m.pairC 4 1 31 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 0 38 1 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 38 1 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 49 0 (by decide)), ⟨(m.pairC 4 1 49 0 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 59 0 (by decide)), (m.pairC 4 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 61 0 (by decide)), ⟨(m.pairC 4 1 61 0 (by decide)), (m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 62 0 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 13 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 14 0 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 31 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 49 0 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 59 0 (by decide)), ⟨(m.pairC 7 0 61 0 (by decide)), (m.pairC 7 0 62 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 13 0 (by decide)), ⟨(m.pairC 11 0 14 0 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 31 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 38 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 59 0 (by decide))⟩, ⟨(m.pairC 11 0 61 0 (by decide)), ⟨(m.pairC 11 0 62 0 (by decide)), (m.pairC 13 0 14 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 13 0 19 0 (by decide)), ⟨(m.pairC 13 0 21 0 (by decide)), (m.pairC 13 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 13 0 25 0 (by decide)), ⟨(m.pairC 13 0 26 0 (by decide)), (m.pairC 13 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 13 0 31 0 (by decide)), (m.pairC 13 0 38 0 (by decide))⟩, ⟨(m.pairC 13 0 38 1 (by decide)), ⟨(m.pairC 13 0 41 0 (by decide)), (m.pairC 13 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 13 0 49 0 (by decide)), ⟨(m.pairC 13 0 55 0 (by decide)), (m.pairC 13 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 13 0 61 0 (by decide)), ⟨(m.pairC 13 0 62 0 (by decide)), (m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)), (m.pairC 14 0 22 0 (by decide))⟩, ⟨(m.pairC 14 0 25 0 (by decide)), ⟨(m.pairC 14 0 26 0 (by decide)), (m.pairC 14 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 14 0 31 0 (by decide)), ⟨(m.pairC 14 0 38 0 (by decide)), (m.pairC 14 0 38 1 (by decide))⟩⟩, ⟨(m.pairC 14 0 41 0 (by decide)), ⟨(m.pairC 14 0 47 0 (by decide)), (m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 14 0 55 0 (by decide)), (m.pairC 14 0 59 0 (by decide))⟩, ⟨(m.pairC 14 0 61 0 (by decide)), ⟨(m.pairC 14 0 62 0 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 31 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 38 1 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 49 0 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 59 0 (by decide)), ⟨(m.pairC 19 0 61 0 (by decide)), (m.pairC 19 0 62 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 31 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 1 (by decide)), ⟨(m.pairC 21 0 41 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 49 0 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 61 0 (by decide)), ⟨(m.pairC 21 0 62 0 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 26 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩, ⟨(m.pairC 22 0 31 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 38 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 41 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 49 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 59 0 (by decide)), (m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 62 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 31 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 1 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 49 0 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)), (m.pairC 25 0 62 0 (by decide))⟩, ⟨(m.pairC 26 0 28 0 (by decide)), ⟨(m.pairC 26 0 31 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 38 1 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 49 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 61 0 (by decide)), (m.pairC 26 0 62 0 (by decide))⟩, ⟨(m.pairC 28 0 31 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 0 38 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 0 49 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 0 59 0 (by decide)), (m.pairC 28 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 62 0 (by decide)), (m.pairC 31 0 38 0 (by decide))⟩, ⟨(m.pairC 31 0 38 1 (by decide)), ⟨(m.pairC 31 0 41 0 (by decide)), (m.pairC 31 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 31 0 49 0 (by decide)), ⟨(m.pairC 31 0 55 0 (by decide)), (m.pairC 31 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 31 0 61 0 (by decide)), ⟨(m.pairC 31 0 62 0 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 1 41 0 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 1 47 0 (by decide)), ⟨(m.pairC 38 0 49 0 (by decide)), (m.pairC 38 1 49 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 1 55 0 (by decide)), (m.pairC 38 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 38 1 59 0 (by decide)), ⟨(m.pairC 38 0 61 0 (by decide)), (m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)), (m.pairC 38 1 62 0 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 49 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 59 0 (by decide)), ⟨(m.pairC 41 0 61 0 (by decide)), (m.pairC 41 0 62 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 49 0 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 61 0 (by decide)), ⟨(m.pairC 47 0 62 0 (by decide)), (m.pairC 49 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 49 0 59 0 (by decide)), ⟨(m.pairC 49 0 61 0 (by decide)), (m.pairC 49 0 62 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 59 0 (by decide)), ⟨(m.pairC 55 0 61 0 (by decide)), (m.pairC 55 0 62 0 (by decide))⟩⟩, ⟨(m.pairC 59 0 61 0 (by decide)), ⟨(m.pairC 59 0 62 0 (by decide)), (m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100441602,5100507139,9395474436,5100638213,9395605510,9395867655,36243148808,37316890633,39464439818,43759407115,39464570892,43759538189,28589718409231,46181904453648,81366276542481,81367350284306,151736094461971,81369497767956,50583172648985,59379265671194,182524567982107,59379802542108,85771840229405,94567933251614,94568470122527,19596021792,27651706913,23354118178,27649085475,57720213541,53959954470,62013018151,195732667797545,195734815412266,178140479787051,230921334984748,195732665831469,230917037920302,459649822396463,477242008440880,512426380529713,24427991092,28722958389,398961164933269543421546551,58794086456,63089053753,55033827386,63089512507,63086891068,34536232497912903700542,178141553659967,204529834561600,169343313154113,239718501879874,204529832726595,239714204815428,521224621297733,521223547293766,521227842523207,521223545458760,21745864778,25503961164,29798928462,21206896720,59867893842,64162861140,55570829398,195736426352727,208931102888024,195736424386649,208930563919962,208932176760923,204533591281756,270505364787293,208931637792862,490441517404255,486042931925088,490440980271201,490440978436194,552013629591651,261711956512868,230925091967077,244119231500390,512434432610407,244120844341352,239722258862185,270509660278890,244120305373291,521231601340524,552018464051309,521231599505518,525629646016623,31947657328,33021399153,31410196594,31409672307,33021464692,31947067509,31946543222,33020809335,33020285048,26577834105,3664450022650534889795930886266,66311590011,67385331836,65774129277,65773604990,65772556415,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,302267762492004626020765833,274910391472266,266113224183947,266113223659660,266113222611085,274909317206158,274909316681871,274909315633296,257312835670161,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,556418657849495,556418657325208,538822176313497,279308438048922,266113761120411,266113760596124,266113759547549,279307899080862,261711418069151,261707123101856,560817778692257,547623101763746,547623101239459,560817241297060,560817240772773,279309511921830,274910928015527,274910927491240,274910926442665,279308974526634,279308974002347,279308972953772,270508584964269,270504289996974,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818313597108,552017925607605,552013630640310,30507002302834934255472677865918649,25962752060549764190518612958613691,2317670402008590994683928187070,3723878398533908715133967536320,2416744297419774144177620947137,374784418815867902207692996,295012731564574974149791942,2525699939344351588941450088648,25962752021863400147132925538177225,3169281252668854065077653868748,25962752079892577304352679485509838,27451673835331179581649,309522645737434884140306642,30506011840789485172599468301488339,25962752021863695240977312612389076,311907879299243541086212310,23909610725211147210967,2416152793,4026765531,6174249180,10469216477,36780085471,38390698209,44833149155,3490025701,4026896615,7248122089,11543089387,37853958381,38390829295,41612054769,45907022067,411265404080372,411265403556085,391706724463775439332184310,33650536567599693697272,394124871286943072905269497,33945864629959086248186,191337842970875,200133935993084,186939257491709,472847183614206,481643276636415,468448598135040,481642737668353,226526510551298,235322603573507,222127925072132,508035851194629,516831944216838,503637265715463,25962752060549764190503219527389449,2525699939344351588937154597131,25962752060549764298616001279267084,25962752060549764262585005237047565,25962752079897299832976133247766799,2357267556681259372349974155536,19148922220425063651229295792656658,101210296596,2476167837747515523381427867925,2525699946428766109927489310998,110874169623,86178107672,37635807919851809476890,3109846832156436216386342424859,2079954478262363281442927644956,2079965361398734984301899256093,116241502494,111947714847,86177911073,3060342529211794655077980967202,111947911459,110876397860,696975387951878086046353748768247048573222,27599554015103870439720,25070326037989090763931326180462891,461828554846805744978694445,473913975381508598435877166,494455678061052546466844976,2416735834053376898483818205489,22068380863841420033864592079065394,295012731600610359648588084,113021456693,696982703006230876627884922821027457634618,116243075387,3733781910583041524623104545085,1383073708244919693518825412262765475238208,3793203039553154290014651683139,291385511383846930658562375,36750364204313750999369,461828554846805749273661771,295010370147117758516138317,85080409585223917500413821525277937998,278084965896596592349352272,33650536567599694778705,3060342529211794655077981491538,696982702843496171580612515704289478447445,102823137623,232141651959884472465232216,116242747738,30830500685095895032031022117589340,102286266717,113023684958,110874038623,101210362208,102284431713,3773395991840173693419877044578,696981374102783336584288512231770890441059,232141651959884456358908260,113021522277,83493359974,110337495399,696979375635865440794415236090395668844905,1862087914189648425101212127594,66464969889521584183671066191439466862,478750269027835068952154479,484784271504135513069195633,102285480307,3819501137640591733,3070237586602510439716137668982,232141651671581512439763320,101211738490,696981373615926277934134157719443315626363,37783490022612003590526,113022505344,37783417958417406103938,3783299521305122794240196153731,8600633083084024076584563507335560,20203548093857361500525246817014157,470287788290532664729211281,105505984914,1938474340153056681989179226570437772317076,470277161668759962972721557,67797605706495997883648211980384342425,3070244840157428127491185906074,20771653687573164220604610439745949,309521760167618521347166623,3723877189608053071708579172769,102823268770,461828407236833154376339875,111948763556,301056475002715806500065702,37783526058004213338536,3773395998924588214412358717867,111950074284,3793203041324257920268678074798,102284038575,3773381483992360453135567819184,25151356591633120091278263918105011,3783299521305122734857978089908,2535602259293131203978389131701,4060590826956706340654743359926,25151445801896717317554086385226167,3525797111177821447951515521464,4169529558678970041954773569978,114095002043,284125610047548079492993469,85080733846232854872144511228917715391,2357267556681259363553881133504,270832000265732524266361283,696982703330274003277621201394617241899460,297430878405763610013012421,696981374102783336584288512231770889916873,207959003208440487017451979,213346123955343256960762185271521448402,37192671561568915329492,696981371668389068341547113952125842887126,3763492480381408740881655828951,302266581756288516842918360,37487819638276377055706,307100217846256132972483036,309522645611314291016176093,37193104116044647141858,3733781915305984538622387294691,555392668548685884668290331002590109766117,24501695552863879513411458949485031,23203690671332491853376231406244329,101212262890,25151356598886822673028004585443819,3070237586602492414317411733997,3723878398533908730519077163503,28558900509164714133691707377095152,25151356598886822673028006196384241,37783526084399740719602,57159562523592106204728568221783953910,308312391481982579375968759,2466264315366692662606882083321,86177976826,114738494812331205223904173639231373277154797752831]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 507305086257667705681709729526406304067561304699986662293910316799298599406248970977102191523071256017652674282638464668091102550344213724776518681534703584417427807663056631072131348810232612506778012647104771174490266302064450753145149584696658264744717585861189569079680111345569339637180233411578670380154046735707447631488011772283221863381320511041966392553065695585265865250975127716880481519339288517696270844844647387190963484100644487423912317328194543033486599212394564892895503013489491118530323499648636880428626278469536210204742832478929994350208086996455071752692861546363312312938550009599721947236771623342024751930435287975061273658733766596572638876982459476532501956823660106488371604925696277545122841228633640729472989837581005298466997225954659302130634087886611925062082309476020354976769106384372123781356900303366700292168826591216719654665877617078710531674824047995211294461189126236137416643713915808056379190543667432463337636881327801003454404194189797562611361017283962658013806881083502887054992671636934018383470309306807097407405575438228254195823686803916989313453552829126765507612602166893214937976213715931763815606917600263385911831871831950539562946611713398193607553170366952630170473402118522145514992055215928290446525814825820416473617208049036748716312653111741741039514136467567658055714534018042586452030408577047519076354774646915190740683072172618281700759954688363319093758281362245116024212480367818895892308432904656529192121107488259200818446620058462773671582851663422746289582315097119529378104659839144919947971778544126626986772714208432440062394972133595139244300148748756314261885940460686837355547275222714166491581938849618100766384186057271396093580762425591708714185015528126991649879151918282090798968225605196301160189130628367224877906409145695552866312215245956364202162430364727067313465339583620428298628630944841065033898696231992158085474319257824416823765856180617207206585388271778957678989389446810792114172236511966967572575944821006496130147402908251793916255744055798043037416471955534200011630602955181738354832359205536350988721566784051651081267407410608915885854874541109013164441481037078328561932922876805659059680729774061396325741221387850159131053362681188568634768559691716861918416965395822456886908374014251203008569555290575611159772351139518345296447987258680149352048835385102388391308149180128036887926315980251060383440531451034174599554985060903707047263661247690873147684885435065593770209076211493773640413501414194976302361347438703454691965905190890670785979224403913433454330900352147367308029298591499185578496408674077353712203386311112865151853462067209468378024081445464566171060405819733108409302693506520755212606332364488563706196125598036472358041103937361334571950459690864665565848309764394561040259134810969754727811925552819600389294624475063214331146535076126439270098334523359879410502349143512818171951235964542928873749467395935153025528327326157686508521136522471828510464068365150417592546630547739304849514006898494743192787843144125213767490507409976993019444864746588578327709751352682182827293624110703160743254425098750104960496561698574777327386232656701409648457354713794180500781025887566445041312617135815026563125071055591540614983174582342136222046868606060599517117992593271379790157109620096506165370276426545744166058995054389580940094855264145987195836701375003236333958407555290897990433395687440385253435241624077043387335122272099121520542281741172162604829456933310530953606221072888402705127049192089134118010751852149263237792811410318489656823132610922917998966923752177950252227766732454840384024598622480342002429861198971018147054912009949130040901622150366578140930458504445381026924798375238606350985790432685915379136096423629263014159839745331347765999630805112534667692054178939169547714550551949407259433699953125681151654575386624845750961971967777871174888120512330084530352088084886164760582984138587942570369869452390346453498739419728367066108636420807292950068587884731476288444762286982623794632056402276784602049416724233389882639876544717636615397023733679765156783900189244806843873305001618333523340730318494991358877343528979347981908909855299966682453032383569824172736514)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [301058836456188620449812996,24989077542822864908519858592584197,70456386216624323759461067773664432649,115170382346,37783526090996810486284,461828554846790351815905806,59818018515166774244110451217749119506,30992789678531565930422283925426707,30992789678531565876414272769593878,30506011840789780536677421177147928,479948568225676996370371098,4288379048182891887777912721951,361473837903443337249165858,70452816175774495827795735522111001123,101210690084,479958604479581744309408309,70457359891139638563532955323616924216,110873776697,86177714746,696975387951878086046353748768250269405755,5709622410003500588456831454266411305614840380,309522350067030755425423937,604413933879797012808522119577184428495440,571733533401487125740041675792066562626211,14318205517736311770423023815163989203562861312,766329623758188944992264962561577501682170558133179158,85080734143412216007620653001469498136,3773381483992360453135567295257,23204007592447390939370031166296858,2832560357779561272978568680221,696982703574227489305465605738508566008606,28558900509164714169720504127623967,461828407164757958756635428,2535607095586705433272448357157,4248764971648702732978275488550,3783299521304960605267365434152,114097165097,115168154410,253228318989209752806616308309103350577,691534197451419366315262964140858274222900,116242879285,29856974740725743914825768682165047,309522350535497500080345912,3070244839271966386554401493818,3763492480676610742045980365627,22068380834827200363113491885986622,3783299521305122734856098255680,3783299521305122776637540635459,3783299521305122741453168022340,28558900509164714133691707108660037,4090301387899555467252322341702,3733773447659456241663342318407,5174208487369903609687018976162391751464751948,30506011840789780536692826153063245,249905248999747463862172501622948336463,30506011840789780536677421714019153,4169528341487910098427834045266,3367345621852282965716307153747,25962752060549764298616000473764720,25963534553516713810742818805388146,253892933046530587658666959617190630276,102821303198,93547345491900665041346250031803018295770709627820,2466271570988042082564615312301,213351479155282403686396023352931914677,3763492480381300689674971222966,30506011840789780536712618435154871,162184964378319173067663356096038966200,2079965361398698948907810526137,24989077518644200942274685422408634,37783489961011701355452,231608917124209741715009561697872138890197999985114680264571750845795989328864,1383073708244919693518825412262765475566563,15543233656667491717095039123870681185661552046682602354734384683039254105488658666474,3723878398533818651929728488429,93545338343149742453170389559822791723411798627313,11329905703673778214841670044435429786872517631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 18022195925931938577208549484010687158424184151540413575456157999401777013958212447431783224433678535765192031833191412791466619385911080560287169215247201813361700509150021259289591562207340281815136547829652485981906224231125322279897013151363673966813066285721171725029537715783177925789443733780201993970142810126953348802290618879837380121768702011574441539099519663553013961483928477100885763538809810665998735877985036462991606291025599406747491264253002633727493758328586451359740526232685599479150788635881266694110957532588876097611649769579495739269338823467578510694428683880546804818449804620594804353951585876974767421224744681040869122735626042173118651766253894643533303963940640052377761629461384799679537179227414981052258303005908467104980780272987029889091083871686686801930612972670605842125261050319310269466693761517464937484792336752833184505296870749124269917031475198188866447989431783538267711530894421225513939245565472606616361989220105656763551633766153200324429136134624773118436897034972529964593067004583865389560103459975554177715544618413188661651031326601235869856416352208603627762928257790111999392501574123087600267029090277612848253543269512628901729832826021298633327270928548622761860249236377234789950902079300797696212830865940074501464657980169935552563880319421389512051260374118954127743068387799642833681707329257551362939606285846381061739368091064750826179162363254947592486787480569482324353924776111979067313397057222923938551837633074488723978758775332555585784263372628035206269944813610426800367825826257249542228010497817316031277589575547227364447280372481529235791515292028657657581585005411196006718549294217371219844892149203800459007545651515757293554652980384304686476432199952658113345438949145320945864426526919299906849616227694501528727300290004581239710447564274456274528344158108296486160481716059081930241709207505679050977479246561669125261440480446858493067167425554988433854605903575748345531259328108875741775434268659043054573708380043891570023175831479782352080749418533815503484127003201511740877190719417051831975008882192712507675251558492313299213366970266778676238451324520333467988372285815038723225444487904977138350766846589376572080504994957234122671575852999651537830216438489074518093341548863643616345812676407187796051634981762493113693922753119263809543670391183108685491530183317773741282392414103969846137561656194827954083429957729681342119412702097892293720025873772251234887871177410561172308454466611110781436441826771285149799573995688100535383040150874666803958520600794245304740222906026776494790350927591176063590574439034458984099683829946179344035918972470974399145821578560067580043161301438798296461838280542140218618951811020422832108749614903025725043752670506315157598097083927559153128815326613386173053984391937551432856610085001464110770695062618558723565233995549474776434504415054000311475574634392822006348050190675566830677616335485651287883826454299460623806035346925102354140872402645019374336925042425786391475354700524319198485400783545768019466132668752)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [114094019609,110873252890,3179143669062061910572315120668,555397985947615214663584220473437112636450,302259202175810550217937956,109799773271,3179184782133695031116592813144,3050428127827157216482003391578,3050432963530435674998702216283,4080405121582948001594859328610,3000909317625070300434263118947,30506011840787714231125196656088164,5397335743342004957008384139956039195459458149,3080149569840360739476367479950,85080896313544063617944993504364598420,105504740514,571731539559820266956078559138598772413603,305895129976429694563030181,34831632655246777521374,3050424501049698372594478257376,696981373615926283982748220930853237167330,111949288675,454574557099129818909021414,696981374102783355927101626065837685216488,83086648750900355681845256572353123562,3070232750899231981199438845163,301057360662648111433389292,23204334447303388507430738125690093,84415795448678549124482310457865508079,3723878399124258614864468776178,3783299521305122770042350179571,70456386216624325530816945786311742711,9317956058027188911068416241286539404453251273538647954683,32470161148251430589693,99063207166,30992789678531565876407676504610047,84415795448678549124518348053125010688,454574999821002989960434946,3109849250008075445644691313923,304682956502802060767794439,3783299521304906568672933287176,26043881735241000870702729293337871,85080896283817780883480220993607144720,696971400267890731298734947268478200386835,116241962260,3723878398533872701733869458709,23909826915584906827031,28337117550869238256921,33649779844097590301979,36601258895891119215901,85080409060284147517035709924977186081,2476109802223759500190170060066,5709671412661668118378207550603078585323885860,33059484033738884519206,20122527447360128641001240997893418,32321614270791040505132,37191554706249824998702,3793203037191682791817545258289,37486702611429177890099,470287197922664710911759669,459410703171527897864082743,25962752021863695313052498836493624,85080896402675740690495679971961869626,3070240004454149668974487082299,28272909928325257298503107698989222762601341634848340106440331003717621052,231610684402702787607962148373227292688254429935982503600876718226032907654462,28272909956298834356124823300101929392605908834670751877914147446704182591,28272990836138835808044207301147190451497929746104019499631590757534930240,28272653798956882934103711256049884054680021213942660079161011614344680769,28272572917472180737164251861946529066546635629772640278290985745806398786,231610794749756267527295489434328020112653179009857302569244456434459221562691,28272653798957485854629380877508094829000830797182916097981417575847171396,231611678119360533853160377764168123216850879222824076645345671933737448117573,28272802093475102294347761195831117030550041298004016727351668314509546824,231611678132840507789852406705596748774518295637873427911718971230689040930122,3763492480381408751883483223372,33945288098829181195597,34535655962384952005966,309522645737445879256585551,360275537912893099765470544,360268454363168795297650001,340930363831955191593768274,340925640961069163683059027,340930363327552033328272724,336094069753274360757032277,319167042423477278177629526,324003336069812544786797911,355439244338615427194230104,423142632894712303955416409,308303831273901293110203738,308303831273901288814712155,253902021312832249476519260,282918750245189330402219357,454574999821002981101966686,253902021276796855387788639,3070244839124356405167706117472,10385831768338823914007444950488417,3723878398533908715125376587106,3783298311641415378067088446819,3723878398533908730530352502116,30911660032861337989466484223645029,236630168396478300677392952305434891622,67796956609947007405797159546214552935,493256788495342665231177064,493257378863210619048629609,4120007117861997082942353642858,4278463445251997265129083442539,4090296556919147956344774661485,4090301394983969988251246466415,4090301396164705704361229620593,4209138803052015969734732486003,115167761780,4129915473879630650048376542582,4129915476241102157048018441592,4129915477421837873158001595770,113023030651,4169507793586349827613654259069,105503954302,105504216447,475112864947218479671547265,475123491568991181428036995,484794307758040261008233862,484794898125908214825686408,108725507465,489619974782594029768021387,489630601404366731524511117,109799380366,109799249295,109798790544,109799183761,28272707718851020802485144700634716009921748826982564232540931390438774162,28272707718851020802485144700634716009921748807168270049057159217004549523,28272707718851020802485144700634716009921748807151345087582554408558663060,28272707718851020802485144700634716011251301361128179160737606005125682581,28272707718851020802485144700634716009921748807127158011864976228132165014,28272707718851020802485144700634716009921748807161016494139471441956312471,28272707718851020802485144700634716009921748807163434345778700700305724824,28272707718851020802485144700634726904274726818513757607436465002549482905,28272707718851020802485144700634716009921748807153762939221783666908075418,231610021632827562413958305387599593553279631166898335480125125245582544147867,231610021632827562413958305387599816604289753281003551534429157191054892864924,231610021632827564021190618724182217002925561562642480845590387222231161116061,231612230326468144569903257249888857557735412644601161509152248067055433422238,231610021632827562413958305387599593553278966228292757680933399179103645996447,231610021632827562413958317362413571278023607705387794538609927228548399371680,28272707718851020802485144700634716009921748807127164062433067800565519777,231611567758818852675779663513326078963291977338139825898488034776954900452770,231612009470585047271862059337701264692920934209114049638930843637021922432419,28272707718851020802485144700634716009921748807127159340066584930920306084,28272707718851020802485144700634732348792597553529173021430183910840866213,30255578934535570724262,34682797512225863112103,3451241804987098059958686524124853111694245130181575504293148942013866,37339633152164432025004,2466253428245301776081257797037,3723869934872273547237672064431,37487134778853997385137,231608916921993685460553963156101263695924530051049032930941510366731299067317,3723878398533530386369204688313,3070237586602510439716138194362,231608917191609608382886146214743379357885446653211066304811296625901167842748,2416735833167861145145346495933,285340734711818995817911744,3733781919733761615448401384897,34240472021809630516675,26043881732822558899625518589285828,20447046011897116604632826269275590,34240327906621554660808,30831778316589461103425851427263947,4090302596825303015491365443020,3179178727911263133165610014157,127328955947359737188614326499625030038145643696945375518480432047510656963951362759464398,85080734133505068915752721102109677009,37192960029468036306387,18778490702294571371055879045584248443059639766,167502525477800362327216208234809529817,696981374102832883205835612903788915725789,696978715322273227600782983254887592302050,15543100273228824926016848230312212881900998989220917950097678840410750434547634410980,1049896470536797712518548264424,2476164203885642158507327034857,162184639830051325739460439622682809837,28272572866454307307190542394872260162653450066672390507454310389992789486,2476109802223759500195002422767,15543241088171680367187046416887435786851093489352530176033585759957596080044831544816,15543241088171680272819003349533779619194136968673159096680088133708308045525304088051,308312391481982578569745908,383169562540061668242523966982472666702215399330321919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 116740799192754890072772221015980132306636512478177580112141712221593777355992141001453614691437171374910725370656484288119999036393653079214138093852259894800097062032593109756453512254758666946080155251216725345635508841249247244045477846762768265499942894348078413222097176534502325094660088195869925180293310549606663783237167352666143407816496926231527212046635862016956143167469734950741861014498296788645363144421861848385565738367312829668395144714242140760921435324817151788666119934226918401564655578265496772539969060424526311577867440202175260624437713242592457932268353406081987924151973288454559056035268113793346992143803288177517141711469901072747842044058770527530092705515145171625665885234418406240768194835067025063864261181801755992482794830839633137637989811446910885420533283443200286191291990680398006091599890157755068219655366438486567336988590574794058011263302104207788362835176753907591989372234391557739720118054496915765209512280211725507499664396620345192625014615675014977738915464604124738051051247304238673121915968934303706822858219401988108347172150463712707519171129571610772036726716667119821595589525604869745575447308036097631598997950712383477023225179777140698348517672999780417770773738828379328616549126883715604629314345308076365487415405124085592593220772072283246328557308236905818587390617449411222265781259989465188451342441914371870898389763018116202095175845440013427621614816496850356923838535609485809906675424521539953885453642799693123202546903493302586599654786590724771263384374830311431719176300439219288179692729168897047814135525408390346683593149554902824630650611216581633703087637921503229041349673211640334331927451990626505260967740659085737458186839035306511163218104227590404356516366687861546589597482889929986055872166892567272347410809336525544342888414543476751347873355796628329269187491784763620982399031382576296802350374069000971483728639036663684092344172446136401809481026727124868669926113474661757608010394499460427907320498407525274844489989945608034219065794015123811734684868800184341696712828968098024663992605973199425051837343717456364320296186176470773659837983756812245317869318064867359431724163360148464081260703266440943116328314869526448133396014352126735090392604106596175225233645262674005673722889208843308762974504627893167122227539051681481838576472747505451449697729716434655289598269931491626659274899993306360195148011374977300611650940210649250763759340280869151130941733523318431924569136534968939619471839777361422279982321654605038043294808045838443368567569069375268930663815026947073971165128110530837670449862701790580480167281281086821710742251830864090994397756546418122000469458593580590728066641441516526601601475003390620348045669142456729335131727977508217784343481981042645848668390206171545481532690647716102888521938547796353511488594687923256487351539276768298360663354806390916741819233934606958189298363009129351573871034730611005681515141133549029631827120880911407696403864420728435948694222913072779908452803547527626398016829036489349204025572433349222286758152755839028872812181881078456624014509118423503184895842557242267479700030282984333700926254760611665562061696347521618322254430619803819544380957342795743306483501252940425219035309397630577718728138807661586508842674475574741401134994215807092497580945156841447861283731566605157689837687166877250024176019976919496431630948241544744341738125835681570372176936426339150928406531856818623788864129663932620271261274550900857686708119192970441492278682587441498242806998976484685616102424963798159272)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85080734133492973311192000337533507075,252563705030938630862968020451947222532,2476167837747515523384649094661,277154422952952319775800802829289526793,15543241088171680272818999131076196191316151042432994483913780980112770835617408226829,2238410805652363463629657445902,411048357058066173695497744,696981374102783355927101626065837685741073,308312391481967185406957074,19797929666752836502499743209002517,4129908215306549972306515072534,101209118231,27585226001110549700297291700278810,4129908214716200112151453111835,3733781919733707565641575667229,85080896402689045958799755536240186910,4129908215306549972306515596831,30830530399284500837764649860339236,696981374102832879579058226062518505870886,309520579431788082558932519,28337567983399742740009,36601709328421623698987,37192005138780329481773,2535607090125532381548998825522,82955900467,37783490024808610928181,309522350535433726526887478,2337458098201018016701543388727,3109858921414632362678089487928,304674690433802034132424249,213351479115647762425252199962946704959,19148892559436573398894741836928576,317309547632615659758158690172641915485339541842368069,24989077512599129068293972283725382,470287197976725500236961352,317311739751245410837715791247498266083292263993185869,213351479115628419612138365896151406163,470283802784874466749060692,4549874753373461475668332866597104210155804247,4040787420632753455921579234913,1125473186273193690495435806302118689965776031868655205,295010370147122172668810854,960849642022646730094657450077185388352966002517153401,618735427528740226835340080152481718873680600147093658484227577471,287759176754973586400646784,287759176754980183470413441,24989077542822864908519858592716418,28272694247106415462503758359150892221797944729495383102527424446674114180,85080896432399607344587011642351163031,45677323562231731524274072920384882694458347558567,15254224193041599898429134280890025,1742413221485042697621715387905551719437995,696982703249649489134168797521465664575150,37045314008291889780400,3065353294821447842948763751723545940189431441395743397575,2357267558304590876233799243464,2238421686427551918456736683721,9220199640366460306403822044739318612963489483465800029906,295012731672674566862411475,29856974723800044570495395249559252,10304702164991035156725123137902297,127329077364179976633106039910707901437760581564653762453695547512724169783611648699143901,2337456889275198402072368289503,15543159555160011575852781154704373642284091048978243378544391040270311570531501348578,231610352984061950868382206432034611031099156257145244528275933106023452514021,114738405440559722310925900560209200004700881622758,307094757591989314265683709,1383065732714675790372481189285911813691136,15543011330428070603167754531875963067035053884081248945522424038567815582001520842498,36455018197933184128772,34831632655242214119174,275662537915365662125954823,76332696027358731559641257202510552594109107528916596548769546,4129908215306549972306515597084,35126023839124121130784,696982703574217583366856150860193460918052,10304662541236600580203819610642214,1897368296895849224766431877308521062324924265524301848384438352485106500773484327,309522645611320887280113448,383169562317026973729444094000902788770626692291172138,15543137330317319300008524382585251498671286050404975672843758518005218952035945551665,276876335278945732292908852,696979375635865440794415236090394057905974,19797899952564673418709661704132408,2476109802076023400422259463993,309522645467163914541176635,1295952782168907747749968567011926811907904,625317445856122726377570487789859473246686134416380476117007603526,1285060426521840920849345927244807078418247,516713542176878468666013457419403722997683510306693115406431950673,295010370129103360006690643,518381345844123950980554113861316174614108749145746574035799054174,373635593088806784683348543974428599967826987006144789100741955638206362949477,1260162618694228923256397456244053182548837045017483124,1260162618828033394447581195093267492184727214053365642,127330230927598923836090704938143038828131500278542656908048974451270757036763627363112856,4179298573119835717876046533221207588850162007390247218346514719250342,13955308070362652726132898336479143,8544917890190259442934755910762204396552219191663666417365708675670497006360265052788411078023117,46773449790209302352231294618601268117844410046432,117291216045414290306774277376709645522013545240565,3424327941285834256999088579126642508625691434995151065586810573789180,315254382410333036272507079973416470774952279653008840276123690309017169441085066812115641547010411424043181273323519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9115054050992857009597246031895941389572248392194810203296950056633373165425188409135549917971790013503553817801701449822194220316461289661695129456016720648317622704529726544970400083166808793629250082343325173006992013685213437334485033617342735937600970860485482840307094253990747004424220109314625258422275684284637062327207381382941965592812006350689425189638090080325340885596498065504052143487281664143612049389345941910301210555153801934217620500262472006031609377607645008975011617513001406077708762166494534257481967299466409910586958907638493762159049138460847879227596099348363928863401771503337413583815883214020460350478658590171282489320434466718549242481392565097934353432278130857034506045154439417857760711418570458435551776402756251065282445591637469862422140670654584184975104444541756020616407214664208199533882847372197969521565572837578477430656477274540946291016306040696682460635298631099436113798471555191814265898450482004714687396342221536850503914751690970808688596855906788995669862357764853207836222232297489227844143204566736863297965095988004435195225569464923545508587745587362504217308449465627476735314181133838169837099551771338027760684159898766567644406641210540602178604096117268043280243510109405669223825280850763660969732095519951145504249079272111130094222369089528743004592885028234726870549799680874181017988899449269457741679062750941062295771643032608998166145664273022761531895277082101456482840298663385537272829092931449279947274664692127209480764092353985005975734371138936719790745693700654836776969048759637850947998986486689474435447442615276309299765338911201647641673902709788447163089162071739821612008285128127245732092748499340842408749618972222764576074365660822012897608463273295200801311496833982831696020471397755541234813381519007039648373067565299331281601887274143162006745638911481918650969950450754687797545612726661564566371267058560296002608028009994370429296100774709670036609675247300806114817922804639576327533950572726717411641285142641211332135239229151166498620044463051800853379548957084814395255562234607152118568409530261782459820448601622398635220883211003794663657901358558134838166067925458905865506745573537573778566953461769703870961855823837169501080334555729153812069747876142941099272620765554192883149956761644334171949492402796849817356566520102753997882396208638819338339882353708800457327934356012554698478551822239767574659128909941251106438046489609188781426699059662529136106414140988087331344515479990551302493305533240416011584075175754483669922849328919867727632013556267626161147079386383671738027106207101265244908229203522302244815852233263218430510029939716537186906731286870564701907906289824199025845651934662331982204921511856726172465751626909614735952321132452198802319686711194892218997440258394275099994773743741989005918537855369822503694151401589037748057758856699073731700345721196996040812562812423825126233784067677912308206262287515905622786898079962751062053284955361007311322110213677238514077321890396727749268211425457274424429774988771210778960373152447822837427854629213257782680281361143549491995015211240992357415614035425353038404135303178214627713586696973913507285469488942355839992436)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [618755515848124752252546635450716786478327850190443749272514959387,3109856503562993133419739551772,45802295342299474359751149356716046729955328999805894467229760,114741705673142131389597112736167535688108504750145,19437596097950090033454100516755410378098648850568263237790059078844618843,1747775317240073385709877531672016564721821,3451264841046417108721457530069440791061190243285632808914799371229393,25317293944034342851228367883247463752879329295933207921163384207457664922431741499636,10225193418219527299371861103900852836386578952683817998589,10225193418219527299371861103900852836386578946086748231944,1897368295901835943422527750987493763199111336504168665734651774404674385423505674,3783299521305176813237878626571,127330230927598924388661780056589822065882337953079620096031585836185142390678268526598412,308303683537812519241292045,28042438110221288937743,2297859732979468784889930488080,1361287663909043520254777381361671472126227,92815970159809528420199349484234346219053782538516,1272243400951683555066681360500125253676807871771711769,4120019202840044132796371835162,8544917884222016518639809538882209356452433379114116774441915345224881173656586929383545979148584,44215464922390280054317524853371710466806782302527,14317775396168736609713656906336626644999149903,2357263929903800535059519707473,4080405121582947992796618824038,20771713134086033581374600306399593,2535609511666448367955760552299,227305653569584767202826605,127330048802390277673990298009861112311579878165866618524748950776718952109412496157448596,83086567492464191703338905663597681083,680645160898266666896528254451369569950174,1372180688714170281162906493997685132106209,127329563157392970216694406840409003851387633906233897517193940455610826444709036805200370,8544974929685063241756383634662493984453885340669146858441607449339947166809735342316829019609590,173312929583762512554079837360714186535835388003005879293759479263428962372417562386432967893296141662918085439316931714191661567]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 366112508361879783284074364630782442263517176548454288059832373527397576659520852233524155067774503743696509848131978530916712653057346934894860110133513665818819728412021028846005131546768663059019060596667723317604200801440576098420663454650938069568303646800496518310125111544709718051457434108278089572123140218627534163489070677595358131659820696828968447593763712048185386640655736931275792968701789603170565616182834110637241631345657374171145372236630065905690426560189922273445027352097770030474942625716629123133809554972691000683548934358773679596003108615247047701042530158276578894778628542655654769220207576442575625925390172785269433066347804032197670481597522722402602769451562056076674569677971522235335166805701934824519342274482277259135108629727242454171864046136188182006776305140381041636398784120464476590963457597749734425655407117380997005483778117998595035367998458379172221291949308873202173701263317429223935865595873859414124198917596354664079809595474026479480789779632900806865590234621232541322274671539016466038768111302895884463067066247445059166403894403259611221785106643540601971629301238851309044306577486568961233487442498138611645338944050620578913961210976206270482799594128403721322643729916895727011076158252820342322845994422399408980865366189218883955283181737432108138120935151688737198660091268395054067025091169706279433220294691928049973704250151042941917946961881399958821034500252588604667307340997467754245269097399547117536711067835712808347084974739274416950833606275221219770451979431516762443744880951700225512147964422565458731439506210005610361344448959607094641532870162578601781842061992937342903533693291625362723498096122683469601412127005005900137782662990366289095271980105171206643405039581178685722386237502436266104705079768763356363789749459589830641724924000251744485805018168405365305923523371234986383123039496476442033889841427826993627583746841202304192120293966680930260770116822207851443110306878981553288051240991061372258152401977919823375092808515896862977831047341875362094881207705734134968229414964454166744281529243070458504924340529374241583174512493946815239075512229083383314429513257708765973104856867531197216271514970453077990562728723142087276147627867565974073264137135230546267000941785118496769604610609907121342267469214164576059107083082878694716554601273281633219486105054305991895601370753291218857464364747177816742588138637728284480389720939998422544157319620777530883985038319743956369045993723949449292250561673975671977160670048502610060080121764217197416948430835184820011676132914984560252739670929561961900494553987618405157162288762122606057790542197815964304795252576504062114730308665863599275475728877539557554434301443333664600056338277692728917535171037210230253360165952653948419442672567848641001403446607219222127920068929733790684155356)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25680714168521618856611,210378477368560881979759289,2535609511666430322770925492959,207956493658659112690785057,25714074064434744971474952225306577451899612429104711260412772,168822178809387606603971444087015480194,127330048802379418631795360452002202841579910681378665916604593269195909235776602949032899,2535609511666448367960056044505,127330231031350445044120340874487972880902502076597893266753414147299476927529521945779192,1372176696729707885017471787361804609788925,25962752079892577412441265270201343]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2054830886429746258328074287210137958910147466792187016783832285363067498206247572993212331160914188920659477253360253414121170579143254769503723966862607966523703497607836758864433395749060189136254569218093574444228082347624875984238976931116230781152583662261063269772162990433884146256810821678899284913167872857110663443187670767255425633446310643530295558221618980838409377992173295279627841992338777734615967891109910498686545326552016910784825141061257462021131159441163624754069235626859375130113316566498225352234345172282421217914377669432069196552679793894603767687515480493167021899286035841178965740258239283242708907619231271392383786593111432835030062001326449413424528242351667482438254719783932438483188894681165598495997284682181645985899908912085634043207268451118295180804442580451821849617530049454677361173974979043945256461756160425018045499984629282009380707644735069632453815430801675915762361228621235460773822334673003512916090499866585016582826583579004296100944782138257459269127265340922739615883542459694625469101542759002984754562889585320156380725560947464427504990547961411216422964683731018833211814156030728356854632154501672254195507150660124393015319805384901358967386631605832113618756864319227336930940646440217590319695009823706041036652517773339839966202386404195511242117716947790877714679358435669912105489299959143961597836248773335101224438858796066490499985668369519689771046448832242624405478865379116599031307885732386862228395398791106072253523552853901882237813732955971394083084340648273982304876737105408835278346828989351192139084556354284405546361768427158328559712081121304383298434975127012488776028268645293374844404950537737732974099925589696510655328696545409635068870514781029147314186067585237875485291427339915541095463483053378451204273465626407873475420446241224466892106859968756811863519728905325933161459960312144483632202738414313667387070855106430664232563436766121706717781753308386375002204133132221257728870009761066126940674059887677352944219808955070719101952830995508319406434931808201333141316689006380802191513222846198320856637097652098522797604727360525117535696022412954324050997588257824378437410604257227373353248452867145709322974546323647145444485924695879802833882058858866062536683978978369280149880549277797181006655126855657868322108059456303741969602010762198292207914272757452940766341992457627926255042728116348030904630628286931458279240117501270874484871947075866538583352719959060988745725502864613966142040320273905945513650506779045986354018383065349443804038391481982234563880327924556447230883325583700105996463673432183523142393365671641140009822690576546202326266248981226615247315442909105863173442173762860022498334824660020547966636609669116603012688553552615606614048354497750736721177818077681743705929544979683677950152182651048056408392335901164)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15543218847946706375951582086426050151560047690597981354675181788450033079890472082502,14929656121781454110424799922887753,3733781917667420008022474759331,696981373615926269470915442552304879705307,8544987156376830324483410727600656775805443725452039138689332321510439508269729325802946320276705,295009779833293012843764965,421296977789431536560476803266849144108797563256859693460037049579,102809328982691751008729700562595643109699304490054505417159284664953408409269205100284523173551414575,127330048802390277673990298009861112311579878165866618524748950770674323011339350283918758,3138925056693694427297842304488662159564338493001012944305,709447976509398525846095919407955510374043670673333686,210649694760369355805887659270366408343185180401727918619469487582,127330230994302404794933275439380722640438370047370519320003420666018861008726889346768354,3451264851091055020404273962934855420270785802068650424909770288766445,315974239454125637945622612469069404527881687657088706507553709551,1419779518984908416343847224147396435930913612616725088370188495317537742130361680119378691671916104737786341161558567639648016768511]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 93189568570277438763085783256505500276165754499222864239167622504444581099007615255598775394252899239078555055924567399771675229155430618804985395659916057864030901635277440897208947535838507220095336000389067717018755209674278707793891495681581990913530778610430381056232844265999524642365584471498238095840363420299069673159771872787992892084169103089957535014922684510519333959198897862784769319580195637364368021028034145306201755636160659013397368846262297600208446323888003361392083669783494211801472740268469587409971943501965217246517654071509100105072035117988218994663432935888030145251610765930769633494418066378861425480058212900733418646994231340546943138770531024669170258360264603754499033887726038178963242766266914963935455621352537204725515124225083315189923135481404301683060332977415384254859980280789317450721955928766494186824609433988261474602302484481169381857089966540055021755296889950351481970742807511706104023563687671446650006766240950393718119483829784716440759880448008654701526290929055634127859936478807810929627583807482888484297309463856297203700845776061967012224812758077942729856035029923666917981613875327143496167900466586724226130210253392612035528839372998281848397560476017852282834369124693412852110977419281473809092233985773803256716506105663998522979620849470785835137794157626814630348301464128490596173001165877130954199913051921242696360650460058645567978892401416358892493487824547713044563216880638580790507798946276450511773375043207907657915432657139146541121028714856549368869291678084458000224530979471308604752061127661541959663681294989174217208952173225830639012611336848313457758556829221322292372877000532160555094555487015611533174969503391609783644883965804001678070533674574999760361301713405544120958666320696126545424967323650279787546159136353982075035335355465929593663527153995087999395147435896137933168372572686573553420474861240687731549302089543665867071437855562166364868153700145969222614612223659414023874300215038557580575247843036890342666529260810428488150434884432424402492056519855344196849590055839866450704909820756105635733996784240456359434008507586323104781728143932733353280926598958152164925520751463799827172534516354474912851258070065317937676999047517698477154427755536659733114236498361643791525695544135204221695135227988833188928933926263511449934780178175777599856334875007827512215712022535418505582802438928419831450963222044787489559807187259538868390883889587667123303826742452747001145054328445680761526002039310370529836053550485365471468701194748859348012700232448331954012774139324193158170912510358752675101944973055563483786816337705898950633942205410624208985328172199379701502659491017663813397024791168793326873412158168490686469973480753471500869131806085864263228909694339042755369648232345637517435476235051905695294513105876042)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3783299521305176784648696471183,33101942368427631102561061720891102,1897365582024744430658152110159429950141607384106198895834371301134843136233971591,696981374021574484513539423709204224548747,28558900509164714169720504396062604,15543159555160011670217533815545153994978090959528284384823899140614455113871644827534,30992789678531565876414268742541199,123626479682905264308842688850356739986,2693894148418124077380078542741,301058541308287839143501719,691536856231969060364920366684918390988697,102820192155,461828407020607583086944156,273244834714925284021346205,4050661917871631396599383662495,80427868191265314913304215336900894628,309521760167550372834746278,28272963854800609927147235817056160467026300666662521728383332377270034344,15543181787241697428556337827737637836022919420859139602245215874167898845748321984429,555407955725550533873889756378362844356527,85080571794990405781694210867874373556,28272909933261770970466725825454130310273393149796547703341070593763450805,231612009699744591130206666029514893804903448303049676438677551418306656083895,5397395620408969713379971680211488848931397561,27599482034482358165434,3070240004454149668974487609275,2535607095586705468452793917373,15543011317761985653626047263085280009052255583889203759419710660377815591413093900224,15543011306906035562373257686163107445933836312783227043272426128595261298090498727874,1383073708244919693518825412260563230990277,27599554059083795341255,3723877189608053051911195860937,696978714916545803743622939935099366973387,231611678173280427790578366397597271405047741648329144545529829952344456306636,30506011840789780536712617361973198,85080895838114635599865756829499793360,127329077423473670162822743774014796568571650952633016299383739108446918393120871855562708,374183153098463745821511475211967241250153042697920472,301058836456188616423284697,25475944480815112355723577530327002,11329824021946307749550850370747825637754806266,64481527950948678277541042907956882223672892106856523624488959]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 26021843013784702194956317481443244805324595663447247144721456623564101321085173775227052186573018399148022873483517945019390436047273364981633707022313914871102714773201342275067332138317583143900245343571399680520005033275413027827678100475145905801965901170218187655109937156750940581349789554629404759646900648929193787887520948237708223489712844841959293318978167457492721224481170666676019037321148743338210615714051171556759685736112876660769028202918440723519562803539200599644805749957233522005876328062771812497332214661182358331486461002687703460963295792428012459135592942147796812429652216601539279694003871189505378884147574341149228519359699490279881605817962410776290290301717730821531145397981078470813092125469216721727070251130852889561691580873357654591967981340594680545511971560416920054678869986428174419040067290809261436893418860752180008259788747595933704744433257711774690432478899592305083830881917026268872640202750610642992155468163234614055865210767802457985974243196941381905432649695746569823304391093201359885015251415753327059664892861258121262498098470115341410243844716566678150590613804620661189176938250965493724501438321833666070266800237956571793773266940627599340775355475048420258020035896897439341476095321489893201487910057321160713433884629972953166813879385540556791324059151341180532623499011715768827936886006379134583736719839372792113424962882408419489993539863082314083289587029370015725031153532309320682128244522981262653534856241760192742830733361808105322421784236566792437095250117109908320216241035573124842495693695197706693933364173918330881786431991943180213190718205600422611476362586438164913879762919714376405051371752047119974201905201788797211207103100652838346228128255831177284344176119528300567430824531837931238792102149698922766167259857308608249653387434788072821841406768574408537295985930164971201929307675125084866844561046643681210570023221944289082593033906396720020699432879076453850548535478437621040739640602430918585055253098268918688477374866689483491195542423570949347706075186456572058389823873286313898592935733650288705968557004666514686872601898653199404458836551214720809088905858744328005848827324275095553476039402438267749280467839207862913155465703939055170973406473280678357030189966069316745442524042462271347198398791341436029781892887947636444240276636647589251453469515955569179176357823575664845611394041925848225126246081254426782437867114625031419558130722410340304077017949116748859496966940910706279767041902839855665096466406133662357125359948518848248307962712257900764784432673983187965535008871343767188715901321587690871841422186743372105049725483936528978443071190883201033598781819227042104566306494889734699568835896817780632179813485601552304471979673628522846364623087950226310763925983730908376915020143051875290850898549400078155145116267403016695224960622508567749755522107777220461870787995899318121809546777155732253760546292432)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3050435381382074904257051631723,46773449599642536488835441033038104138830840012918,3763492480381156539303864475796,44214974365898902536844484252674918008472383725718,4120019202840080170391631831191,3050387024349290319090063024282,3050387024349290319090063155356,28558890586300848794977315641630877,28272909954657347732392552426137136724884669661913048029360847483947065505,28272909951362320487977830699977218461653588672183745196820757418373161126,3451282953047158262691875268152588024336556856831188319571715946848423,2466271568626570575564973416616,28272990839433862856275554553647305331448742088294523247979030384823640235,37487819605291029799088,25680714304861597835442,28272909933261770896906939863891465109072735846581706889641592728950546612,28272909918450020267645443411305207066978954899943775256123444753851621560,3451282949029543432829207182858611724406871896109363937029229544612029,231611678213728576719646772410948024093754912637534588324224127033621735678145,630274048386891338086205759363072087956803476134766221748678631646,5709671412662073875523514545575574218505494753,1941294314267947965133415948515,4413800345921790186,113272086564541683604033428489026689959479353221356,25150801994495520240926104226668781,284125314881608709078589679,67797524626382444011397843746247811313,459410703171492704633397491,264782501767774641478082805,2268154009510857614275298369783,85080409377227021309879242989396697340,27585225986602111447124855753580798,20608780322353779587519525737079039,15543159554255606882855634363556726928928512505363460558620096191503428126765512794368,81853547887129930875219642709465898562784730423566,10385851600772502340019491095224594,2268149173217337386396398395667,25962752021863400093087526690988310,25962752021863400093087526422356247,37487243005998113792281,1916639120629130727936314769915697615642907,37192671700111676973342,36602375751210209681696,270827720891334403118473506,28272936878394879147091836514263827992435842742767264501913804030719959331,37635645810052944601380,275660471844029208750072101,28272963859738128009026127467212283247377227194798808901403107264688431398,309522350535453506997756199,459410703171527889005486378,454574999820965605759787307,411053227052551430178742574,1897368296895754856723364523652353405368403586153222494886812103197071981246030127,3367328694677325181649181909296,1897340247425039681033356927396062177027790241159142517439574420001626066938896689,3723869935610413561351290265906,28272963871255654789251431530914624655016412608995926325321205166149869875,4129919099328275318710998049076,24989077542822126984707113854214453,10304553583165017636569135665094966,4129870738015792058647037223223,10304702164991478743359784409112888,4129919095638926503969087955257,20608176124192823071773857920721210,15091123008167146522075523541246267,3723878398533818651932144410940,85080409565416877166995646704291881277,84416120135610193864954839932163858750,84416120006802767036113277992681087295,85080734004719403193737504735049457984,691536856231969060364625128701148615450955,696982702843496172789390761366325755388236,85075865711395200756815505926088335693,80427462463830570631743914838069911886,59819560017913150879960194246011724113,117291216067192362033093351970797202057443707920722,45677100554759139857337213325492865941911745274195,128617809089700860333219428829049656055407378112856,1248192555934793988723529972610682611881254232887861593,305890702577699229794443610,276871612173775768615231836,1897344774419002277927555948340098154130551183037075032663869350030177934220075359,305886274782577213576651105,15543196621294210849188745264178918781410137258133302191655598138341764650129052541282,305886274782577214113620323,37488323869906533654886,3109858921414614328486222700903,307103759981406268281626984,461847149182795861154799978,231609469533569614205793942222098839285069744462963376498191640095320507294059,696982698705854903083654755735878830334316,3070244840157428127491186434413,307104350925728376260305263,10304702164991035156725125017772400,28272963882774186984768951418168867097030867866518790653930035331292602738,2505874764828293120124231491956,85080895838114635599865767826764046734,309521759915322405422932367,25962752021863695295038106232693141,299841940057662551689306519,3109858921857336192854469714331,307088411101351443051356572,28337333719248204767647,3733781915305984529824146792864,2505892903733876423708277285281,1897340250406661502713146503044680181009880799728789522379740515063211249099874723,1897351107571878042726666043739283799060180540676138157171116377114920153960030629,3070244839714706269722156671398,461828554846755158048350632,85080895838114635009515903272312676781,516750701368488920529641676770926194356614784837138415530352452019,231612119898526596523705104248801102465506430875449613541649171500716109734325,960849276335010646989219394831348487276977704111645117,1897366485104396530174112790583953605768063958562510057150771548652979854553522631,28272963854800609927147235817056171361379278678049119995753212448899211721,3783298310312817347042902778315,232139142337788194218975692,2505885649293406934004113482189,1377619888536661486943304438776711018979793,18199259295180862886298241711057086235334222292,305892916078840100493894102,1285062417361721015872814403268259692421596,3733781917667456036819493724637,80427868161551126602700460879222710752,309522645737445878182715874,15700770074212332343911093436341554752039952870,3138925040614678455493360353549093369543970002796311421415,309522645737434879845343720,24989077518644200942274685421887977,231612119938966515921314348908203414297693506435610553242288818983098704601579,231612119898526596523484424890916414453563958054793567010249075951011395674604,1897340247424972271292255464408184430843696408082741200247171867613505276012143085,302267613909159947168195054,33059411971728812843507,37488252021223999971832,2337458098201018029895682925049,30587141469525158161012652778725883,231612119938966510698643105423215747677648038564660070310439590059247301698044,302266286590349131931689469,15543011306905372846431093278103810475963490494875007815983279588872923073016411595263]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 44412638779424676107225782773672751644988359410121507473913551512522178187182840663859452637996287370582474316195979644351741755183789502086079690885458028554915045443155528985757174159628419855051383563947941900014929120303591509541872914616532536880082214593122457904826351810207769863377207979573815769452339000614283696425227941066380701106590443346395741482924148472435782033379940402359226771571327395438271096089559502085832238200941611790076336435417545312602526194064773642624587276082077940111231345599072078873640412780932048688099761020892443731879860891492343922257554030596820631347124460877797251079639540084507948766483739560655000211795371807865824216529121592742429944499207253626707647723307862967954961226224472370326775673670163159398914211651655651018128412429804077925640262872856460580778449912955746966840010818982418093827531894990751914365190375087691082375596767932603386352257049799631005462802758645805256637752383602800032705776560761936393129687468140223160818011193667262667462560397109902724135510592170971143515353023423119957224138646761958054520872489235694080553457794918319849506668622829890749660270395341441023663078768843842385394131871742422587448457605403381976375096745215686458314384837181022274675590335787949144388632805725104857770385533776581793647945742637002223917473812707961348929099144123888913022982776059038610394512221150685643339651744997186915883115875290026520745463970725460477577260794810104312450831492403959711304252567351113884479728125625452599228678541250220420910661667596695601891482113907364429608902200404808527432879519074402601202237012758360342389419728999639598342377613281460778196896228038016550180116517895083180841468156404725650985114640336584265529892678525223405545848885679884598115570068838243413886753237231476712868183198599170998316016675512381863180811418789399721678956901571870700947511792178141930866883292165565395078961728654873395456307690754206504742604069440286789849684830998658379588803867673731591753114753590741949036068103472688441140555785192599677312748485730240292673745853826065474183750705761942064045855110860829322858110528518913202364503319845809795572131778315452659656948167108579585249590832243713383418247100629811542199829777905987985845445970130434052893931397857999509533386328816788553538347719981094171180304745740183953873827838674571158238151249035923236695735065933601314813159933218065114042705468987078912728497863660324531198966527958514140276958842747389678546130044230839589167288848405678374422632948318224533828046879232007055473396261417309951818127699963815366812592316967483208977349242040539542494817380398470470696779926097689171241461605028117960374277872307284833080650044731780180858326427838098938087235034070289479893759510353089131574003545285882669488168663474594775173474180058201138588371924498166515066564846827245537020154978347407648634684827561956431226961489421146268783092082695328456534139579639127048226942559417376133481118263752462829354319731992616878204981089593119969337254620704555476297067106615460937836239558698731694432953297560834928946337934673540887252647041888713857940473664621033906593342890941196723576257572828507483674486510163448989229775405855382796507945527768987786037456054528371107445903268430662456491613751591813654701705387584105513264125354494188063296366075784747594662140063459044083881932700525386249793896608301043456037101670817677604631494756)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [34481364113432920647118142201963243,3179184780067605682460779094764,3179184777706134175465432163053,37486630375695731892975,307103760629918017554522872,37487243104964090766079,275666374730075200696230656,28272963838339135768050631457441964486832275686906384182973738250361119508,231612119763674199207387366684644607299898951363404957059925874284250904404758,28272572866454307307181560005586173395942257009223066203154512444763939610,28272963854800609927147235817056160467026300666662526450749815246915248923,170161873954815084375052454067580019486,2832519253416520878227651765024,84415146025284372579520258696100487969,25232585334161117277179164223906594,46773717464511158394721261399979636542615818281777,231612119763708756811910795888118749642690014582494254922609794829771060159282,85078462147038648756967722251363066690,473913974660849086315438937,231612230528674327796671604650710449335899938361277466304773598157911711032184,423142632894712304760726393,18498547963760391418614599689315195,25962752060549764262578407898850182,1043089252426623530218159849680034834571671079207011858097906399673916704332379935082101875666,127330048883900671491483567325841112562152194560305692362846109060526224178970380312257516,25962752021863400093087530986480621,209396152670297243598186361250047290505404882182717193906283392614181114377810875330470911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19876224593762900467251762603615236064763283234845984321102517531909894616159012604632876383375915141593401073754504711506023313116221513239837713282046759978880357123461306258036427731000659503811753533677252464935410586004308035379225828321360418453123981449249421302116718653935952617840990072299624955673382651417883622906604054275020913295373999797861385666895281244247601317623337086257910261492666251575476707838259109378895722355716176292492081233780275594859363197081075670846868521407959797465630430187223524503439192520821073464869680197057710081046769597780709171161702671651559765892869008805549771522361456077863755221631202741511172835617272461964103061977715334481422893886410476418355506647221267301703334770957095060628531733096787531747219459043781864820679574395518208645256394203366078579540505854448109836558809438433964350446310989152328065350332523497182549397893530493677270746637211292425729518200339008972344702242430953005764147001403546797319302502487416671917803446226728603660820609371774315182045130297211730886020005244712914511857324516543428417854387338805882825200745474421158215373384317359202427710407042461967024196972057745972760240619425358537940981607034219955603957571409070147707512004887365473187650484944094468632516663606021934357074582544669126784855872176337543534356970768204347150887552286406103414323096959018712059986976261919199385086444238419310071086521030543526886137039499128484400097809139275620499882457933152309360423504891019544835888992975003252215525225447435299154024632348552155193490654342591516276816510756169315886420087588483842358517475274720846399711277059793028755936761606076017075667007824964286479122616732711287667197268548927688837193734730294241665642401619722880125611865003522312345903616294348401521201232375946631607575804427021356811376401781928400880122008728225500612638621335828197525373001698321915369592120127696704665344306541574197631194340273922568758573137025318904990741090680664596537882582123341653225251423592970149512820359836583184777768920484183479472110662981467884804135590689772239406345480554424640022655274573040454526017856635771244967327251317163239070849067309897801129946094795246281986363644078442921549680038416561927715614925881404618409686442100412424543235943198612661613524984220643423853583470761338976970447134768306811968070452153312879415896732319101667072640739431024759089339802846059680585233740521176160171692013249126331812761317165376125599430195356025273927803296469240479650019645599054531961080298626999832154542939921295007486202477129648927309174992550644358860795041589104214902119267796181241378429840197231584672910812778777548238479559297809874570387998934067253734336114499850641383015058878126584864947024221978310996672110944841966933365482062356174335298361011682045073948395121245405931967348908168407310582498171729227604190972446680838203841463878895393789447659676189791638629)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1897368297558592105481930153650025141569069255971387325320026713676197128968741956,28272909925034247570832545522226494174447465483447678228195342860613329993,85080896283817784868445319669868373067,1916655063575693999305181991629208116864078,84416119580945347859700608164162217052,85080409377199215278122308170807026909,10304702164991035156725125017740561,696982703249461283557700675128945892730243,309522350427345129734841734,231612120087246217367849006689124776876898901415785261468926616151300913767817,309522349724715414117590411,1897366487313009246484028429172883079175848916417876531901620125934717140076995987,696941492394537228280374326460581625505173,3367314186239072009213235209623,10304583293725960377582953639683482,2693850619857224027070871643548,86176736669,29089045152491930868220634988484472983076289965523682841636626905477686629076662082869218922179021853076127056708871290758562,28272963882774186690499873825999408932917866143908934538829150720626140579,3723878398533872686337485448613,3644650234838854561046080103847,127328348626168814357896103102517547678156180186813022785291287510131003672139313151354280,10304583310648117730904779124876714,383170292933779820497694561782765244086710713470690740,3109815400085126236027799545269,3525789855851890215112350803384,2466271568626570575566047323577,6899417272801561621403983107244159112561369080943497625835929994477169363604778608178754517196958636798256570,139587412594372241574744636457016206942702816273857,231612119925502998838515774265534163102480833859693904881157006014685138789828,231612120087262678842130720898243944852236201294624273835449333323580128503238,28272963858093627787904757600773213269345804914513416122449516348036228554,1897366486208729878717973756422752215002315530674757280960726342598598864990905803,30505942506474107692912768907486668,11285462132876209790146970149352479819613873614,85080409535713575977602562213203682767,3733781919733689516059767317971,1043073831945574927219884876615823750579443466796712114260199862319924280541549988413993788884,127328348626168814357896103102517547678154719711113420177963669982356934360888133965456853,2912634237413898940979117846278084020257906186029463443874999160145688001293460950,2882991462569145994950683674115859915847469069955059459480898018639662240105637335,2971919787103404833035986190602532229078780418178271412663201443157739523669108184,3001562561948157779064420362764756333489217534252675397057302584663765284856931801,3023794643081722488585745991886424411797045405206794351826830287167591342853596634,2934866318547463650500443475399752098565734056983582398644526862649514059290125787,2971919787103404833035986190602532229078780452076587379137153289532046260774905308,3001562561948157779064420362764756333489217568150991363531254431038072021962728925,2882991462569145994950683674115859915847469103853375425954849865013968977211434462,3031205336792910725092854534926980437899654650327079381451403726169791046044755423,2942277012258651887007552018440308124668343302103867428269100301651713762481284576,3792994758161947835092331654368015881660347263441651088232827189599932056149179626560101500346457264410750571973651342817,127328348626168814357896103102517547702103981666607486600608699551553768895896588841592290,159656301898848417504724124519277746208833711880765973367147637303870084832009955253102051,10714353050872760206939750629883275648555137181194129335554622454750686949142813182472436479895012,13918333604754125330532283189137603820459193964729108490458851977729208205207897275565468029232613,8544860831298149803785296909236828167157673905858096975807287597997902508201048027562304713467367,3023794643081722488585745991886424411797110744075082739233559960243498593094477288,1043073831945574927219884876615823750579443472277655497360277216977305451179251489948018910697,1043073831945574927219884876615823750579455440879626788125880188049820386704304905102483924458,3031205336792910725092854534926980437899654680899485573499113104491497917555877355,15543011306905372846422864148256536584729489949537046541867069795397584688080826344940,8544860831298149803785296909236828166354008691367353673506888941160969821902614981814018789025262,1043073831945574927219884876615823750947299276421373274235849125628430787535656230848813016559,4697586920870006608968533405545223333979262478431502927428811292808915359130947120934633858681073274946987504,96247576751283822822193883290084576903707014171537886170942700243339372768057857270384365820285494769,1043073831945574927219884876615823750579455445264666972463820373117526711740699858698525418994,57572173384840799061555380517115126552998205119771584692719327788186461138091074868432248360677063302008119961075,1043073831945574927219884876615823750579443466431559745057865263663677351250384528461973825012,5761962914236634686466098088714970893475285288492622405337395334895617907962141313332627315711330024461313525,111561135438135769923385264355697591994444218496365038751249344473730243475947298637686440682955875830,719028061739005146032131581214751081373396850683472145092908840029421036857539718227662004993829166589431,56377825827973983315448,15543085442791611398423830720199513645054259221071820756481907277540238004536599913977,3525799527258447132141183706618,2337458099824385562577063781883,77467883603182897974032327557381499428756253582846,224883964683284996514391551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 41033544731555811324533550137982624160883556431169560123377755708641073634756399523337301295243265716015177738803472013114171105613806824122853906690988053540646158507169338971288589996383648019933301218927789363019886647292027914965312723890727822296195079300315988120899542309975823809695831217701515643626015659949905495506176087550111915015433508193504510178605098136092368371515424133357205472880983502188935143529298361823556424187393445669088123475103363112385419530810000767499532240504213869837992050042239334378373251058139099277049518760183258607260940614795044023844204117262074847495025540648353907608481952851733132642027118895873669492408623099637308672876774437211713887016640622133096504995746381978036456266803602578777154914313643602387777228827175657164123249209873742679872200113942011216738960419685891278227527862248190528440663219932461129571399229036948583670689237023312919878059755723928805301766391648324615959286599771176844884458996078577695925931714371727652065542367595882698129036327670209426060037035035637437460970125403804797327206842153049955296406655295912594064378095167951471271153514122578952441899262354864209724390405418271728107000020209106053879151697205458677155852188578399474088124377236708519071078399741039345487161090349698159154458986876207173441861129291656187781130109371566670008985037911411797172284600618473830207953676353257632830622440605466041009303272215208039809422140560339012314880255768215189680545094720501611144459995087965003666209989137765306827373863249716824362347588779634465106201757365217295471710959778887137566641188474616022168102400868213605628012677150048186846825653369487155002009222756007929094177564554847579863549930503713426437146885540856256088392128067746031772913355372521446898815474498980775310170221668440896075756148667768928612377091146229898325175553305738998498584621702497935340002872904803560683293921258402005444103364194240190062444350260762470407021304655784247104973724510169085944559969598004041138146900079782448039354448645350295250325345957773300694183074247012838956929064447366731435422913896643438382873388386090696715735580341467223797759939733894926908463830294617991040072202630244022659535168711290811013663820695178879400825896303139828202189767096493674623295878789214381076587440744860241461250859532835828421048099112757247610840275578336388403118305194140563260569661191213982778177042884629049629955084670925305145092181648918559030236036939471694210860889455794214895938294761760452079064257632091584168663730968177962502486806994141786623080182956656537728184913645075702787239650581831335985980370593467222308353291074490996025996350723365887869971471321240213037857604204978612985211139859894845672302074779598447404794266574055600654056556490557780686883739830861614086586979981336130605355540898343539483457845574576411320749270509960419920712230050120077044970687741017592030060315750915362100542153958478219878256877319196351404895428308108073659661674072005018183810197998154797942124859250604091111301095510269195283659023795351717032424947355144605114149241180539597586783799977)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [55317572496410190189862015548988010892086385938183598116078993734103405355770982647144831537778366497263691376140,5890277881765930156295221913311240858610880485709453931391392367496108729289396773936292354350042650129933846,15578485232199016985468918552340105,124241377063805567037165555320165036206519034193547,5709655077114132859360162775944337373491865232,127328348626168814357896103102517547678154720736980377716196997751921680081502122059474611,28558900489821458171881489800275695,1897368297558416865824375364039476837988051197046880056953206384650963142327936796,934043556988074350245646040149321732073056716863360047019415778572426535582143745221290874525202591721252,8544860831298149803785296909236828164746800924898554057431852912379192299211748736366675388147493,934043556988074350245646040149321732073056716863261967304800361685491601372406125433539275221382841181995,28558900526089675608296524681815892,25962752096824622490822376517249001,84415795567515961177601501204367517674,1897366486429585714094836166283559684963303069943857621564230941836234404777961451,232141207166150953997608940,1383072381613111950741516683247670796134390,8791764696069650585770987099596199914099775547276939681233196084303003920188157131011180669001664598619321885525696627258261301237170083618542004223]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9666896236494486508629482050561338659776693643948825494573136805066935257115014634005886077912749480609249658666622738912352034620288531763630823809647360274219863100292947279199507057240888101297627753903783454891776506893141653645692538201829107659892491533122996891800070181507592087027883199770265601745975717452351407651417196766343835703448289457007505974459233543927447090059470753378235882921973646462216737092390700994467869362529331275366414729819945607328942161291135643787257163293364705878547618323305498210991388811241004985687584257323870574520086710121929069835504555837789008850202833967050690857178923560825481342090358796290949350540540761019005485495786449632581502949056210988330670615648035318284411431648391370645460451874267587519337002535722978334721316235007559064761239360579843121985775797529133941136731090225555997021643685947187185692556571334014385583595515162641503598678326359036085283434503999081381242355761330361576525576745090743517587684752298984792913607553935542764344938855160655444967204016532046569800115432176652534000156730293894768338872735885693655061462412524337987004006343679020256445597599685900258381960559150555378375294664915381666410974187745399865026097812517389302701549069993869608612028667168447358402962672177886592285676669874391116928976107555598259230599787018639634153497958766191547288373235014134482248397809812117523325075606222583222614725886866628194594730701004320321399060993643577306976976307230389182196462501476338162057795017755518209703646523603782111608790001360562085318783648216693894278499325604076907563703875548531425985758030086317271974185384181029232071887072684092070047902532754375140197587768307372210927894509643329340006952151751344604903988183281064412086107069812274977008022109612348320176550604277590034586892145816240728800871066719739020876809005576818088682075258695058780176901319305726925262874238060228498563174091305553236685884557274337148035179665958082966981846363059191909659289734741016767517542317181700268598993445011057496833339448531837489058643493591135000687456003020933745147606196484221617293759000710238031174243065058203436305821423899182378287559488174076496160295589117071297165264950802465188932922988702361145629212032737478420411605927835424538835675615435348101963789186706579708305197517399100143992702056545153011080562553866273949588827880387065668214046601466242309875651446459868492886070166333352366522328232857307733697808336965892421865164137320827815941311744074387865260704503959152458771887291133407495481246730768682110519297606026557372197545002920097494358476113269080845874575269858819569893852195598645718374178865382075430057390129853619757071380676419200308641059747377151567882685315373068655885087495926968653973087801991444297852596392996600707058610285679802162157101561520121461603244237020411477368)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2466273990020326920764349261934,3050387023611366506345324652656,15543011306905372846422864148256536581805906730268191702972617564052370373826828183667,87771980192749651615250437160003794112962277423278526132595292224282764069637728344108805574566815869,2942277012258651887007552018440308124668343302103867428269100301651737955763693695,3070215825937757376390993782913,28272963858091618330681783193674871194557608569134038072050957556573808774,8544860831298149803785296909236828164746899004618285042259883438529352044619618306605878595430535,1043073831945574927219884876615823750873739490461193473037613131563766422529819254900966762638,1881881656486588758395619584148,1043073831945574927219884876615823750579389578672600701493894089455685551520732833767605020823,38482632055767094140670225658226469554672326692980117441192326411928263534401826161426740757737976547519498496157,3023794643081722488585745991886424411797110750721547424878683722867118835183659167,696981374021623998488333380076312665401507,304682955638128525574449316,127328348626168814357896103102517547723061186491645365149607140801437283812625129918376130,301058541092115064814184649,28272909938199289150347506397820803722382191484074043326199046611427272908,5709671392055145242794871184936134354597226701,696981369477859118167781815900021531486415,69999499929994443192609152280468096325606596645806050841136597150590378730973337846075509142062246096,8544860831298149803785296909236828164746899007606690292212019115505686632590667294226308902627537,1699015332611587564762241600236523903864647700772596251276715248153297301216739749310320814290,28272963838341747164972195585910828843900092248160217452337765063406659795,28272963846573086429433340898590086916656155034254887012615898513133545684,28272963856446113773360577151519902012000258064151302206417377693225199829,37340155633507915409622,36750166096499361032407,305890112173789270858410200,301054999191141112865401049,459410260233429169751369946,1257898213499882300444222695643,454573966659213070905878748,1257898213499882221279385463005,3169280050826692272139925956830,3169263123504034425896656480479,28272909951363928210683751856413885416631456908047419771061857455521016032,10304702149267915897954249730959585,10385831787685473950608843332298978,7302192384999163925776390898788579,83085918455395565346629861907813148901,83086648671663730686843616574586759398,83086648671663730686843616574586235111,92966700664109304935635129949408144855674447613886429660003593524007415872276532247980608844869085416,15166183718956130856362584737223061293096380650,114018988890145794707720463885415250497198703484313313976018522545637504376639396158828637394617706731,761583211840383426032722984545551522657704823117209831996701108668147508261489574415948305393701764671724,5575850607916872174458568039835841545949948141,10304702149267915771846862289283311,9168609895973645505203130618915057,85079760439177883240811205956677904627,691536855745240747478556471756207105452277,2268149173217337386396398954742,37192960029470453770488,29856974723800339790458168640317689,127328348626168814357896103102517547678150335518319302115363843521178635994296718419241213,10385831787681637027841511745792256,307095494650952599532644609,232141208373124451031230722,28272909918451426387474027335504749751276858286030876059542656607457782019,1043073831945574927219884876615823750579455445264979204679988602472322731863213771774079740167,10385831787687245000189298854504712,3733781917667456045622030248201,10304672444757948457363901308774666,36601799132112662210828,8544860831298149803785296909236828167760275672443889862550968396203002948339805882617446055225613,3723878398533872721526152505615,28272748158771021528444836701157357433720737274230391418295186657964861712,232139141112795901434669329,309521760131525973862295827,231611678321568363388249337578119355642863511454080826646481875669822312163604,33797804220431612356886,299841940814130934613453081,270824768637654675441985818,37487243005999187536157,85080734054267234994841383487504132382,28272909918445801344153438460341072792551369505005891587556811304470980899,28272990846016885421838040591189395787985857334852043087384464083740141860,36601799290457907308839,307103759981399656179149096,307103758792297621411768617,231608916921993685460431342560378965974354589003130607185268887915778948999466,309522350535486496371026219,231609800844354206618942933989696528205816262463637322521520121822098037811506,80427462354872499639222193505715136821,245252951014500257569193465950643169597,4129908222390964493305440774462,3109846832156436216386341906751,256320610803686895212603713,231610021632827564221886234755979021893534688238246995715096499581079812188482,3179143669062061910571241384260,2466271569954772120498770585925,231608916921993685460431339566127486492645300231556431286911765308340135995721,696941492151148313036997039268576751298898,28272748175227272648469092519372799108780254266326157744176892194611145043,37634745028551598254421,270824768637628274278017366,25475944477188039748974507700365655,46773628239746971983053137051896172138977656023386,23204007592447390921342438517287260,114321883860980586859363558275951438174,8544860831298149803785296909236828167760373752158505279421567118263394502966671470735620904790368,3070293197190212712658174159201,469074434423568045751544162,207953688888859985364527459,438393618103867139907199087524155020538219063038585352703416423983254422434168297945663624110378759541442933413849456,127330231038771994816245693678692583391301568284058430247132916882788248204466238338247055,470414361634350745381545544382882265527915441228378110453140262501296617637476756381883854819117479456234544543443352,1742360045062593073081029545318426418227609,46051471422872489700721142378118201807963469006893348452074237683551316392,1043073831945574927219884876615823750898268402235039960572238889610232630852115456592811665834,934043556988074352732626524500355453280458611187839604767012369613135993617350668938198657966904059931082,934043556988074352732626524500355453280458611187839604767012503466605851633451702688211518225079287851493,2069084291781715445981461312949943132367337,85321634238685003414777866139250372809642746489976461825171399809898162677788778453752478243030490958851545026617363321914312290988796111906365329517053,315249721800844035200370488592191238584466815809395838940730953873938931540888398207126155352288977924984937249974783]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 330052137312789951711994699827706346284512239208549556478010479915042322519611066578751891590297080365446083763290790458673710289383229817261694036060314726558814452133812606314982761107444928238940490897168855060606287737908780874830824679929996487949633357891161754606762000205351173245650271831795225121459003871026918050129791469277396107305898138207387673796175942470803526078284733129277170399805226898908204260113506100119705907213679614340526745188987388914583084341636263587983909587427704745050129467777794014325253861286052906724218802956220588662655878967178975363053722756677008365845626530181388437530522250570960261295415491934452406616638430263421283243643767282321358951147860258371802960805083128083981600192307706771809393401507241782785355253761158058743218348027727870683553110036908824989410436146993429505222782795076304242182875023862016537838076616622964623561350863335631073711999979150307865437372012390426971049038070554898263702908681284215839993250809820647725968824369050003152428560511755786826611257648869503946805632332433304640178303398966827570125372539502266321687885222356987594957868551562900007184402256978414529781363571885511481404581273533022553404530377621296645774498826468531937573249098453282175205949989116908259385424319442623741780929523357183125507222321101475674898476407721245949917519014552156163843541604299419536802630021129024914665709813826377188445685833169799307211721339422777377795629632088296754251832279822173427386502710048015081655948162516584240525369439116537088492348838076781499483752213390934036819416259628796593481765333195209821121376725427810311196531505828925434738179834241368680884719020589467467598214611262286982529313525940811152171449379061788051320603857422674241337924142062753354639422546992765457441706518064303747938143351952157262719784149714198620842590371780661246114112941762154948252427666078285933369679892171059615712986824744222979883978335351831471240357235007737807370998179968902160320802817339330368529716350732044467748732960074793594256579054027344639913000857904844209422060800744926266722130679953011969137551484807097702979577062393209780402538015167413054231266400131263248819607201422340832909745935155845794102464773498421364177941799220457564772751667946230122894251025877377020265339426976876784316004917486610062930105293569595465882861772361791448037919908678144173179677709804637777730657110706247879074362093990399937466359960688617907351472196356204687029980803391080794283743257893527430252296503271590037643311190888779963995735236150678592433725678607743923334576148719413641256085105853902501031498460536208065772113664785816185061678915254709885845983965407374308442439693883409448595576874323229546215176945590718645057492417094475508839179974576487064357656980334694819546704494125343726054548702081841230026655767473821081511054880509399690062579239313215639420118624782595011567582934049061399810845643446536274595449236092753626729222837812403492814511393720794755118313657987428688060774564864407533497973650445498368064679580588177424163232607298953171165002049865771033391680300462334983305262320954859565003879024650606259077964404326658961340313011115054444416984820528543871999600493510542759264265894234590550383203425239544293411829616105029229573367392004271128752)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1897343869461589884816226705380591917929400698912746328879433581822437750199298962,64283799542642188922484821643178869826274946093550376624040859,28272950364954248811740674826483625135237097405268611516392124947287649202,1897343869461872972484759057113673642306280905323387411185619679337326052419840956,1897343869461589884816226705380591917929400698912746289231502401741059336535550934,6532457494243150179546251763995825202033824309696790458890526510517404242432046780595205557310231274223512540,20771366434702966599720164874660838,10415098319730182229757666951338582393830560492522246252203546865656640584071117391580103225578142756898507274938256911129916328836729053852635114494,1897340247866818847094219053788619408341599102209565277686029109744262053327416319]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 550560564748612764196410078023408696327680243452212311517427764561000088672311322785054627356359044760228653063510295499328161264461467569297268560687388043242513981108007076777042921995961889585695723114155259861602184451693924035355734032786785138976409242738910101970417330963377060135707197815046860620818288284531233904137370784157231370644368703884207323609317428120981201190417753480432388701242245845496546670088055447042947717011422809912211878870013545878104850349459470378380672268395174167007604466395478945211926836041907198944311826421260596341705542829206234844576444627692384231790962212375908226152437066682197137560102100834654463360223603555853188784474185113381399890283937052687991713710334046661754670437065901489281951771474827933221633773644076823758811267897125508574807091513687127413592191149336113731622538585732140376034526961853276788485375757530807374398910926575528699288253377203094945002703859652741498450385998088973884586643310541118177301534488326872363272654538422210750513001437352376709998942046343384962978239575909659826599169939903411422829029287466942486667676386267529148877092175358512330378740415949935441715422790091535905358938104056476316270556033894652631212827597231728526849532169314406434858673743360167110243412919153456256725251572296670160470275827049974267923254747568273792241816366291912883431912907810103882491676800210293103293391919677390895070131577687102157888902843440645564601304433430228599197421833054450582183161819454358382428143250903521336328841497381737415540647660363281881377889572810130297154057005067145280491840237450277385560953946433200096735592080666902431239409890131449836920136873811478159552336464046791514519718127912865311735373195247875428806784144813746290925875724770608971007811429435470382145628554226539340126297328736799157157618779696217826880142559203623343515686319612293802560898923960594986352891464787491889737306044857034795919259350236130989265439058604179137120587677754791083738691096743606639546754466514509324667897941525585383187397312601801408857019373314991987343123419773469317526181033440038281212324483352721863884630471954495815246997111347432955863347407984485134742060761207557433537033213539292741104381260553491820489852479159459579474304035186496146934988296081944369482247743838160529398096470253269217367417845294209268368239084914690865468896508373524680517532055247563209177845614168002824731306482431692565519050336031635212152438459437044294304617759836620028861101057217128082029424083770736543296761847469685497600928644155421770371805864516225484963574693031601483851716115481525796854979703370653888329010440649196335311381312557285614177452792362337259708313475173433148879233647270995747275633835558882501749351097896262940213615050360982779607888)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [85080409377202842055581152058331147467,85080409565408418376039506800398019835,12133042815827785082950561706269047261133057281,1662410355061787672224443573419212519593772969856360212326192522868952115647863136813487238403,4697586920870006608968533405545223334310735034223455413941891151651464759661169860877061137681316935809314083,4129919095638926503969087434024,421294165647839118647434449118787599973726329235812699273155587483,3451289532052378714530437121388139330598896882649518703355623174843804,3451289531047257784185868097810487666802036610756390916534070408392093,696960766443924451971751428546430065126844,10304702135973716342882254030089695,3451241804987269732388722938871143933615438486486661868108997144620530,421294165647839118647300601088794669448419370877631362531259035123,3723878398533530386368936193524,3238214510916713567783442769757993799284802299718486942922538106226500330005315323902636104544238637442251141908615343615]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 61237676891509465133311566593855790033049480522243902904511139691132247880829897219139418432672109555414122016505268796118266247072622514129721437919561684372560713232690506730141722574058533785208574408923821063489252192500063542216196234636012944496965040316356457353873337473113403224596074293080763722190408807850506955625027124211832478263171006332679598801353845164563632549782190301628439800443685355140640863044704222254218136483484848876194939648090194345453768537706204749032088066729763556315228308094375577160014741626537790473840077052557259197466644407412390740111554005535523036776293484786356558579754817867454496343805819043186633071160746396360413656615769192216491710018462442222408699706565738965319677300258352624841594294075743794683109497496751835739649423268434988701344543116084721059704526452858650482144806329659693833207535824869780245309263736323161999946788900493539899650465515828869704066618470940934953415426829821952540083554974705891333174988750808394347519454586560721262253126092484542294455448888582669349047911575140687981423801620077692883993821530229401056048816947842480400042788317420021997304127277393374482503849430630204311869467579461359163168988305237974409782998216137396852895309421845053266775638159766868242692892864173067218432428182460459257577094607913951018326498492427709512800292070895250361919268422038297781116904442168818193870265593528341989520707560582100502964029547261494569479069217427590273667000587058463274219323999446945175921180805621171060931097280079569296457936313954026590819838362307755954315851081897171389408593158369656592954448311720316490440703439137928507482796419327294318570896442952235631926271200166349398030626137765478473284734100928660346035943649234720174222450726800080478705848322210680448592469791865211692770406903763454634830217145909981297478436022328888447517705074092028950978936797648133041957017422382967416878308467561506730692620025956183153561999476972481490288775854432718912016082565164902430827985364745417834312025636265464797828174677021601920483789708376572699463333725343073393787265189313226807567642272339439833800200177494966954636586913121434624449381995285928620628673391178474753266957556075654420185737907728359573693187239741800701415240117691983770296242054280713800440526228646249544496943909884988738573616906582365890878013707194242274767887913265701189680477455072202728650936717473553882030206314572522361785868736741666082522597548151070172349676122089704815341519680611853843410653238387998914103250733453168743072710443181185767483929974284982282323008240468667539905033089665634908231306782676177114848287171532262543098831466841402859350749488908948744652352741606790127596719466992758402866605945591900428583123993144483387782475894408604822449257424394049635303058849125810329141368580495024)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3451289533458449503257053612487356161397414159856446322915566905732653,231610242488667873379387846177047691956290232472600611239494598350507903036974,231610242488667873379387846177047691939954020079756695738994403247916938702383,1897350201841470055483383077164796984697673096712644125923123162052433678427237936,231608916922003559693150466439617723556229088793479854764336930962702427500081,231610242488667873379387846176682093523169309043974359173632606009387895762482,3451241804987098059958686702558039948073504558441058822127179592379955,3451250038937882060272887047593453202695214767670091372858422653627956,28272721198819131412292479454216978329362090460040438444730814871844957749,28272748158765798440314670092875163122771861858701863185639390452573810230,28272748158765798440314670092875141342041598289674467585733611152511086135,28272748176873781689187532353575312420046632604331293131806046819284430392,3451289531047257790172178804317866019764329685562286165044770104421946,3451241807598617599127574368313599716368859645604931188945672864017979,3451241804987098059958686524119405934393853908959344495421988732677692,28272572866455311790599751000986732016798077467501629840121082141551636029,28272572866455311790599749539395859037993812361158161766785155589846871614,28272572866454307307199522591995061220108303381564500814890830264850984511,3451241804987098059958686524119405934718451690780285486542738297204288,3451289533257582247724679828044610899854768834541170948692717801320001,3451241804987098059958686702547148253551326333713772639448102568472130,1897340247425053169235016758350105527109856532763222230600423404020131716251528771,28272572866455713525110813555857081267462134512201916534473410150673952325,355546171559313835568739971469492678254138938724299736801147358416221679791690,351927668770647704461753378187971181133724251703498469174914308915974394490443,359164674347979966675726564751014175374553625745101004427380407916468965092941,1897340247425039681033356927384088093934710411896648560219291841357114502836137553,1897344774087462299231068068458346997653853346494924717748507123870097419481132628,703364613554276695125256114345089220394932286192947070964037516466750232905534828287674232874918215822934,231612119763708756811910795886656891171655869768207368145794710145704429629015,15543011306905372846422864148256536581806174339210574070470127869889038534196693446232,1897351106467167218724949719297569609148475632735535567877888675430827946180619865,1897340247424972271291853533722721750708728848909691369991774604986861617898729050,359164674347979966675726564751014175374553625745101004427380407916471918440027,231610242488667873379387846176682093523169309044023876775204021220383860731484,231608916922006850702265123817478755161549688838996031219998340186853738819165,231612340619557297509911976798959266328822195127834203282390906950085957135970,127328348626168814357896103102517547678148141927807702819078868341758490175870707246968419,127328348626168814357896103102517547678150334314079061394710193878249849235256399271964284,760352081392134705081859226189547941037677406132874912,3723878398533818651929459994274,127328348626168814357896103102517547723060455562420729470164470140025825660269885098307236,15543011306905372846422864148256536581805996102041667889947954131705130215238443085477,15543011306905372846422864148256536581806174529783986073864717910853093878688735440550,15543011306905372846422864148256536581805996025807119099404571886688001681213853150887,369115557016811827219939696275198292455694018865724338654398253359505870171816,354641545862147302791993323149112303974035270782519268149466055358516728966825,351927668770647704461753378187971181133724255516918317429791268233331264990890,358260048650813433898979916430633801094449958127878708351086242269233505644204,351927668770647704461753378187971181133724255841476490005178405643800756367021,25317301342063956927690529826827703473935242008754553856885958179839731728355396169395,15543011306905372846422864148256536586191348589378498092854218651890501931411625488052,369115557016811827219939696275198292455701995126352873438202437889453192392373,2882991462569145994950683674115859915847469101194838383949378289375127878425161398,127328348626168814357896103102517547678154720737018487347450149182455768681817292608876215,15543011306905372846422864148256536581806174529783986073864717910853093891884217151160,231608916921993685460431339565761932503126410823389749924159115023183785504442,69999499929994443192609152280468096345354057527057869409413590905032882281376840103102885386078269116,15543011306905372846422864148256536581806174595127507633901995724958566930946534420157,11348474202161780387650772698902361432577741490560916542957735673150694582861814167025650290568895,127328348626168814357896103102517547723060455205347465447708444044340594045568172275248837,15543011306905372846422864148256536587287474817347428614419322363633168456059234266822,3070218249840036748217132199629,15543011306905372846422864148256536581805995933248985825484995583700117475137106882278,28272963871255655451319438930897408825132700847679985180717870398093668071,28272572899366407273301531520309793154393772547856758189659968548453494509,100622078200849846670938887744319819634413553900591818231645622819215881713865227071463005924898385646,231612230191615747856407953665193809015130075406881135378102070551578905161456,127328348715106186474504579178792732200523328514053817483003797652663137106264953529315058,8544860831298149803785296909236828167760422792022755120658692586379076880976835625916541092769541,28337549850234918186764,301058836402119036642307853,3050435382119926652806924218126,9817646968226189737500200389095183,15543011306905372846422864148256536587287474817347428776728119212712416240849885605648,85075865711395201199645450086174732049,85080733578840223647791740953994211090,15543233680189637118432864861674450182697519791318085456653081500098070754973982142227,85080733578840223795365693546891980564,1613521491629760006154000876897387443728537728408377780422551545373094148258387516241558646552,28272572866454307307181560005586173395943312051052814181664920760302710555,33060024428309432020764,30505942512520507894598563736071966,301058541290275639657803552,10304702097282629752856511823785762,25962603507745050016952017342148387,4697586920870006608968533405545223334310708074278997484344900630100604331841840275053505731711081533168955286,57121253199980494108881136647322221729110910297529555772099261587271735246743218204348852378886183531352244236184,28272909938199289150347506397820803720388024932180564240874513304294535098,127328348626168814357896103102517547678154720067947132724536833475019303914593664255537089,1897340247424972271291853533722721751333285871284708921693452425471678532394692546,28272572866454307307181560371140010494916331546555994776126048602839855052,15543011306905372846422864148256536581805996102041667889947954131705130193245794611150,10347230279073853786528106274135383878857625665991619783275416429351231416087868365831800437682129,5709671392055145242794871184936134354328793042,15091707401711376030528283101343700,309521760131561158234910677,28272653798956882934103711256049884054680021213917264077623818804744433624,28272909956298834356124823300101929392605908834645355876376954637103935450,127328348626168814357896103102517547678150334180263699173456173869007859820376159481376733,28272707718851020802485144700634716009921748807127158011864976228133122016,4697586920870006608968533405545223334310654154385664065887514233582381726975633174163556366938766908173365228,231611678132840507789876926634250602996252029190307807462655333863834378317805,3525891407391751389027144642542,28272572866454307307181560371140010494916331635687677604673428395576799215,28272963854800609927147235817056160467026300666662520400181723674482847729,231610021632832501740286794894436076562548404841939025463000951072013956689906,2436553755900015493228981956595,1897340247424972271291853533722721751065611557465208831378711470287935969264906228,1897349297768344001919675375359269824073544646475390123448425870982398317434253301,231608916922003559693150466439617723556229088793529372365908346173698392469494,3451289531047895317296645073844010621571063826391514433285648026972152,3451289535065387547516043888029318253738576762378649316698359741034489,3109815400085126236027799711738,3644650234838872595242509938684,231611678132840507789852406705596748774518295637873402515717434037879440683006,231608916922001914188593160199352334855492413848707559043209418659588318965759]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3404199529426146774795527989002558769204816100873324846589731388454685521179022443590823090657755981359394551252506059090968537352954369946140772752267693986696773004289828042021838007287315678193932591950710668620669663018552511852878772507814688941793835726739891831449615302937438854743784304845616116723380365920030019108296964475834243279912796276973647116208408073911578009467047516472491540336077854443542198780421672580074544039686136826390374149174378714944609413361255123936719555856944178525307082639358420397242562763965217315447543689923757044711891820825248165364142371954144317150913603714023102549309567293276773791566579891284604744014590240290479360894374305158977954456572516502504649753331125588037383138781414792318224363833865885575260529163276318519086220774122687099757698888457599757703200554867554060876015630022699170228716468943625468411058402175633189998354454134176560998543128032611876520324705591643849736599068634932899778106264225854614437499446397222307994839975849550923889073909405913764171344732626039661946241398040662059993246426160831826549362407135797631479940645463773143840182190920400595695695858178010942592094711010657280204392688780938631150361148882483530072673886205636909188686318405873925442976170460284212876985370999568152358652433270111119108443625865009106718419412743274369735848310586487518650144455372707505528608595563268538213758496660204441338991000275673293533233611188470034533669932156642716929194908947873080143021193840608233672990059076228547084904177796387156871614664653771228125786444479825756470242595429083428480903339928164119484308615980375500552912475619524437341030075456289361393803490772499270233959393527326205411767023220451601404534948404487385711253459904774495244824100273629317745283893947546803171330136545860367047366424764677319093778694525596781977410324477898234326388467876409871457930943346116131756514466582200677881031284109110540855301317711403001673015032399923505277304616493981167414964048004233908922985450159023164135838631723555926853482865325506016918105095211097334234800392677181798100190939887365043310979588071268039736911945823722926774456633504596316087732203815712485875510206623350520233143756699638100952076691449708953214375451482074652323777398059400791980376044580925323926703822519413348658134083908533547646374657041594754272881540514779421440201846626974671655714156257093719905893178541747352057170540495412716842860209222744022906052722317053996039346984351247275709479130586043995308441704529230732888938568574297853539293970289360059022256397646466156741719743722454813038593804731549486455467362535985525122069339679434004044225721567810612971414426603201315981855423325966421486147665138608042212075751137491711860418457620900220858971854820751195934866270949558614882480717565143119853232335854514063631837890281425431151123563816122051148510678538548769747185195355238681424938237532706288425397596592641875998201077470435253124765467132340878281919143245476776937092630111640664945540931169185561271281101805064519751225646561193316551974411426337897180807475192813799608846776924355860827635105978371282343821583405526821830998326257670105153780475247915723911633445602753829305770255806656283259854041039647828880370783715326899718662689840792170888185128225393546127119298226904139813690789418800344687604991671467368131745699308262669779888203660877697306578955741591097734945471053795339694585868922629957651993)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28272626839005796262435593360199597384343001363404118044794940026632024066,231611678173288656719460281083078391571911092751805714982721980044750267625476,28272909928325257298503107698989222762601341634822944104903138194117373959,28272909933261770896906939863891465109072735846556310888104399919350296586,304677643876572814881796109,642526221317092234733374724950148107415569,302259497341767511475597330,301053966119418794485788697,33507709397909322960942432741175322,2693845784153945568554172952609,3451289536069723825177912810243044561451803388955026187812605263097890,3451282949029543432829207182858611724406871870713362399836419944362019,2832481768008691151386056273957,231611678348520081729659291660054222798911125654906533841868136555255635914791,3833408908202914565054968114813166550443363300878381965174121212971807575147150933794888761602039893598068782738941554735,3451241804987098059958686568742677062367745940824491532233120620490801,69999499929994443192609152280468096350293383806537444280249504739713343646905141097206797583015030853,301058836402145420894842951,231612230191615747856407953665193809015130075163531849931574812623187932885065,2693815559385141724338364526667,112547758311488095099540072910522079570233951170637,1043076320504655614359318479902251890590164679866178141974286918174945301343211438852885721169,231612230191615747856407953665193809015130074513979696694236020901800771334325,231612230191615747856407953665193809015130074514375830252957222940423347777747,1742414546169283596416676143470514222936284,15543011306905372846422864148256536581804836294498662233061823849132453308316334043357,6239010626362569560881148834937804977160970822705518583770563197405207804261696043041646700370673247044907236,84764510446173010219238246597717064735601669455812328730651972456774731200204026495766875236279169254,3763492480381408793662777602280,3070196483124643542324197961966,231611678186760400320169715729958605279735582500803895527496745571235050828023,1897344774087287051349003501080744420034445063233975696430442773490204584810131714,231608916922003560697633881634534366085941196391659753404084116282481271124329,28272990798285802918690426124546254487257071816616949596636812799995294063,231608916922001914188593142237862453641777682960217962213917398932635323216317,28272572866454307307181560005630796690997714346141861582986380103818097096,231608916921993685460578483084389608703854344661764470086259543741030657372648,15543218838900781119486504396730673973270156472452073988331072970025422349885179703785,13918333604754125330532283189137603820459193964729109828519897442935402922414806818312100915360238,231612340956617521950838033034284999305979040552233008614031655147814509621745,3451282950034149429706268501511409101196876951706056169036169780408819,12683466112047372842400537852833297048737981468289292046683538603583480951211156612299713550758397,19313490812987289609047720030914590465873424895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 59892275714870180991953074636810793198315758842687989318268610935939350291048104977485769327064626188554672742043167130176958939835034045803984058793798658176237541269058973621062988772350515053831474696937135690716848337252412692901915647391464162508306085212503866131781765534524969343081215552386056604385030513316248178056410776413529898174585910385318678909828174019256015499151456319929691307706606894022525289990160557078274327156045324419160210580982736041221161493869674216736462480088607923981130173699521174103279040250289431776281748958775326246461372280387894766634558777872737341665901783247649782914464161463062076800517292542767024217619283229466273443988820229837454095906634166944374201545490013044666531506811666356812911733204521080247510312124298403095706495053636178422649818381800932383702033927199752832149451994146221418426893068431179505434254830697378330087190313407830886490964499901664822988662278467022592464504000302881826664722304992999013085681966753691857325319950119384291505259769463707666205615188016808274633146917571937688702884023750656037767858906972755738805108257858558663690361814755488939026907723128789637659413568726869095676572661467560410970874607250917340060853145145842065237636609522875554205332398653847782460278024194572181079394732336464926452756116590749715454832379005414036791008949868994298760731017806353389084502298993308536643194606009136427610707356883537122645735263272372566809751506422453516064812119911030608689939870772002978064941417587488344063581654489671278769242114793207576180682160659733874453661186142076859283519342444776054583410284795452857457099916312735417974737925308084873543004556518018858891245220506976074514144516231700890748819024197717675077229046235814339189755602200233631848275414033110254321800405937950624098415073431694189443092044425711816102922100292496863702357730128983056256336145369146232782195041752931575528443778476660933288227933743158624060948181433071583551468337852939112389586651320999048206582941795311529647774020967916130218739366696271939976027546466638644016390490041073207646319083304189161759993337370645427336733549473216085156758571162814662331427967743836772867720738714831235405863035370508412959671362962693516204167723642600103646260942492379092091223767228214029652473977934440303206708462360212519188949802268146333337459519760830272019456546343401352625548837329630107218842343988074952795420138855497333079203141919613528815187341283740181931914620581057163203831820594856375049260234485329694416353513485931656804283898861765609221376663095988034895531746251024071502902380112511795387029080514278818693635869583102574962551334237901319998705952765077481680148869360854750455251123027559243516435023751003825694369931219261709908768964003924801779559032546573542603192622811849912641240582964247391720213816138908868093119892843795867923401655164259421895013600082089172748709185507539837883749459750238030419537406627144345233169551854068042907021236484442767734882412861879906369189367276702273975785920375030822546391172286)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [28272572866455110923344216434503753031676613674827181394348374587992191550,180784175798904427588505267738562015807,3451241804987196157634792045227508914999586621765003921106722868179520,3451291176551815090423940921801236406194121755866418060942718411223714,15543218856994509770174193865539555177463488762270460944045384521958388144346324284071,3451241804987098059958686524119405932121550523850993421460289237234353,13884958807317861110494860974978704568668526706570210489337398087162834898292153876483341083128512,3451241804987098059958686524119405932771063012232485859160024384025341,15543218838900449404296129556162100035600998504659885389260432397565066364423798797057,127328348626168814357896103102517547723060455205581583703752887612868706632373155914462032,28272572866455311790599748808288195776938156320148869597061796378598192038,289508495666156943870718062270528057828951901037841516251980231382020484510640,55317866135913618005376790795704818491529894018885539438962649138979154345436109108101167560049897124414689424311,304673068777850539761742776,127330048698600758100711012560381530961002858693178259220233520397395805333002006261445631]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1130557626998277825819448217309563717240874243304863621812685871710696116786926945612479715710351169670593840801403264928341262313731096390090986290481016690963017480118496069188946696689839589524823049777924486817905617224745835567723076284697260860704071882600724722961748039452283501131346719901167432209874369424144606910534529846355102859067118069993246771001389288095338036673683607376597337365626592823965194577425847515738681571470457152263445955538012722002291421581093018342242315937038557823981499328189160517554695208433438621227788059942403199415303428854389130184359035083328171008661587627101302315611151720605921715980090775025978558423014389633903990933551087404890908957691390565781039484486390335828900966260905725864886054359549051895714984218903650570966332876723614596171332050117879645324910659612074654245917282693837804787536024473476546070412325554204987070504285524735795420418060310326274024265312243888945547050562716673485354934436430955855253991110714752252668673793799982201911123587662493565959159828953468510582685383002682291037442303041482940246683171566016357110831586896346525434947061647924193953237659143367809324621133726333839106333754647307161390999002516794226700528556131659089451923319504350622911942423617440256763442032377777985920420804657482289126458140179310794953830093305455478669135966501410007519725432663497981104593205782141542308963515092164338540055365438824672243019642267745697868450211128950445774178181442462665142864545545340168767490613487728655211025748837796350400620020460667862102067965500644326647734540141529421716067335479527320779087535467692411876975260265214836550185293415021560988393571361934830085519346355242624806778058931750373950210138395900120723818073565839089929608598721232097958484328150129354483878340580262762303498680450053879198491796676976011272493843121259135503753909622928551537744693388959698764673606964805955715789064697863793935397144732774896716444120210253926710321088695673518631184079355720044575563735989767192799687932997670344974676552082477516487336415138835437147736499490106098416677441030383092506530394618356639297144450747534591569736749209273035326856362998739466819525346989304900261437562295008991080574385077194211148689911017024593821669383598869499217783040449080370817374592401084326030482866399964605597688489415332900737805702933021929487247188993201678131361832075234381855016605726177913066679555638592638323880907209577920588337260640108176722422052277601329977728006882498313589241151252194593689113823204453580761978105460589073803055368208173424056838135615089341077746615704325772147116377919044682728957593792418261766936372430814580214612918080325429131020492007848493550847615003686434581150164229319324613945615221891329784902894507250353460406778015135540723860103453727429937344912752220770335230774439976694427812253)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421294165647839118647300601088794669755534894947059005240643040590,36750039964923468756304,28272572866455311790599751000897485477202208386618267196885496168755508562,1897365580478321883249377665670695695136951846965748037932978193635110027030443350,231608916921993685460431339565761932535801497959559194542510156793225382475095,28272909956298834159935460323170908643037125206881139796567899033017005403,15578782372871574755007330204497246,3451241804987098059958686524119405932121530716810364855382488995083615,3451241804987098059958686524119405933257840840302274310105500065477984,3451241804987098059958686524119405932121530721646363335795977644946786,28272572866454307307181560005586173405248232500524279161994238045929616739,28272572866454307307181560005586173395938930575192524193038945482837570917,28272572866454307307181560005586173395942338039816605522416954680287999334,28272572866454307307181560005586173395942338436003358012915913084800087399,21371255154730444752385372828592430694817853051585049615733103228700064836898058188137,127328348626168814357896103102517547714076604417841197072226380850873418270644857190528363,345595288890481975024526839945308561173007858719021539063088715385011386463596,19064335845212391480668511814239501993179861125716178664145859393521640995468169819501,1043073831945574927219884876615823750947299277519060728640441927635368541951289619426749461871,1897340247424972271291853533722721751333285865966499191160161301568168757258630512,1108278880003383921508936321831076628570321908383852838498598480111844587420217964994708944241,2831116606590828339400923872831967733129285832450963318231130418751918452050769267,761597976850899604599749613639868771626095071131044748995430077808252905793664067754107263228841948755317,1897365580478321883249377665670695695136940955271225790383608707471135555655579004,231611678348520080524455758465811516142439556399034581950215891218161009440127,61933123455941812750034485266711183563390347838523049434777410985236094628526978401654453287453866153671685354884,373638685502644491103672937877100163856212377236087650350506094788248415253894,28272963879483177575857461741511021047413173491135456608980020966934721932,3451282949029028484393730146955323619441468091587300935036295460435344,15543196623103130959693872254361566465080806049555564072068734612163678151265815377298,3451241804987098059958686524119405933014451919013825166944987176514974,3451281303524471163187687991986141062091032438329338561210343161607583,421294165647839118647300601088794669448468937131437523897517618592,3451287885542700448011856611862871291493091983354058227698593328018849,3451241804987098059960513757999773470443867931516135773959917564868002,3451248393433324739066844892602489915080863443253790253327502567290275,3451241809004688387854190859412816547167099589184210114499793124603300,3451241804987098059958686524119405934637044683678886140055309659944357,3451241804987269717420753607892710115656998841820194812853383412856230,231608916922001914188593145233575434760795274934312187299010613948645649954215,3451241804987098059958686524119405932121986334355704779551565860320680,69999499929994443192609152280468096350292178308750153569691095256542887195581692072206085427682653609,1897365583129212618429467024601996481623961030550593376958663774576514849989473706,231611678119360529433835532817605557110283716628872473801046470886519301486001,6991157217441164481868415943056242590193231667345187953317525062455724924104920713319382890117804732015228343,6752669206044142822921971532678810851016832765977238774622990149905228638192662970049264305115163419591882174,34130726707951869153399098559514070337589684522840667073870478360246961365314871438859829877227705389368730036948181373728192,7725291798803307368181804187669341189456826053026176720013762847474727774475056807808406092712970565943080394,4697586920870006608968533405545223332985410997910237490992542176791742439643682750124435805788392391864268235,78202758271823974446120739916364200639543366660928982061781383792258036611729617736136572029354161612,1897340247425026201059621445889677269692438930521812787922359709928075125759161819,4166348487719307422599803956973448935716486166503521177094343590105781471649606252917532615903869804343542911957138486764,18763565496788302499010375582334534989004096205766950886767092561147085912359999708977032248356639910497375180221473509248064467917616639]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2371072505747231981338912741993989291031980442755259583983140593648610153805808091860609179570770004953477404189849149128203728190681749175580927989312955842691281508330968085782997905730075108397223505568706972127609473122683076945813510825159537211106654479056899279726428276445503990829477033249891537970792240416724593977789998153765199644976313981536434668324381766973652369764686692284697257105542728244322803178086369440037860129908511696904224138488737505044136696299035721021554348812948963914386010674414691294097112865258692221934022715329801827737750282514066009000000886811868099049742259319884670457546763819696470132430906355680867353283943996105811375995567734601373286746256304673968548513074041853366125905722884417742038434091662607018049590369784424163855938379557279217959857120953483656756237479695873395574781797827378684122212935987691749184398726103307967326261589743422022520757946811571075712261745558715825410083940533485246124309925033729307577387427984034625283401772213346526561632149708432924205404378650809535678687642510981234194839477941922906844026804519685610316729411537498816120422339140998324363908397040884919951972729893313296000900073451532104111379890611776150887815519240461766850372943921749017805698513925936113552827289122666131043820005765199597889798587612444566539649219747216288428357624565429808179455564827816410771027541820421409554438306400749457853476680533866274248484215337296539962302300915616487291500366952676336113024264982499304413134445373796897475575122024522062413076081353024750124716266241896566642926171687179356312153252977025349514447311131373086947169655109550151450517834072812559456616598797365889335988484244570384832283241816421349740638714362292763058865636337286919075803138580073271267795272834102121186555305345204330007771374165799088229372192169681580584653147017615776561497356638779740770151979206076930965076131947706528592161323644234390502788534818161720318480540267179097138601949832893593324949843323011609400688104598161277432975079454195684454039084564188352055571961792096907216619013444667271365515502856890474193815597529912701958897427177345736333894150528989111652821935281677355325942633161741894402910847944034280073998528582915642516374933563651544362389379327377584957703821315332803603608116362113395830716953788024336265649557752922514459140332621865130039500865298361226816902442075802303820052697988620725572360255522464755456188036666485899542150031862724786109031474112548765609959065372826156482971181475256202993119605097939188413468728723849917463529056153586948760182741123070943837044166677853455765314026740861468333416106415332667878423333257621282356818453914460614997068435952468377804241108774112077985393499327160057883233957696974719119816238333942049450255193785035238278752398172209806817232818123291457928871844565128546360475308207431887958309762580310319869172290009484195223964347920300332347574916871113675142256750515104745621698964353574275819605867678569683380646229160121179665342249072912119161660012092182168274935569491744458719925983925882264591233398829528430196)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51427510455058486163000561656347005547902755234085859684005756]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 381 s19 13824 (Replay.Compact.unpack 381 13824 17733688284602060126411714236329787011678375774253055880353127607190829959379627851061060278087997263159278247818448886098729630795458636847761093391089752111341525368476483588700604274569268178863802357758728247846264164028002576800251510797515724353013179158738579053082926248270376880995995465139038618909270067781440118517570592673165192874236334862115112125240255035530794194221073628641460619980731254688995691369626360279734318061336916041864451805661406812844902525711365078684502792581596067161929951571469200328126047515849146243264560029373069245962433464495983174529161961678287307152063785626037976580114202413019979869747085094278831094718037025359319729995774498177283097347422278548435238778139137112227300004907610371007117704775061416429306939198941726139940529576904601750782740354427170903999623124940501499916059617276990350047279680354871844524547761873348694275523246791675962910453289909757645152997915708667118979262217556348150108143969315602161874835680924798181293058516396771603310044829128500969579687966948393177265300966891831338188203040177596978755512327539988596051355415663049022801612776525760654024644314090789254556064560332367705724330105911345987806698910773482507049796358178885760575885035967019886988152708723904143372267908295095013440306318315116617284401360552224508891769395579413236086376077077502196760328823674709793551364080353868466531304962216449450275876697626148665072174126417782314694836189988736148741191497011118348430604037956675870871893939151509909455306714583258937631423199461592569214517454000286832797882311515949839743500485103171495917211885884173565063859365726071959521219070175110719755407883383596653268907073963663249790014582239711892320924281519846801654067007249090188336157825271317231459732909538722567384785580523257927789683106375580025860533603079310391507442008712779298962020215878043609925613419990375911477857286440839724013842326821066753814914769010882762642100858345105166037206926287959930031146966281646962504762441878745523972057344351926846109474893220352116776)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142097004953053282318651904606432394820986828869744442562576384 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 14204
  rw [show get s20 14204 = 115792089264276142097004953053282318651904606432394820986828869744442562576384 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 88 = false := by
    have eq : assign z 88 = true ↔ Seen z 23 1 := cell (x:=23) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 25 = false := by
    have eq : assign z 25 = true ↔ Seen z 24 0 := cell (x:=24) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have bit14 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h14.mp (eq.mp u))
  have bit15 : assign z 80 = true := by
    have eq : assign z 80 = true ↔ Seen z 15 1 := cell (x:=15) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h15.mpr trivial)
  have choices : ∀ i : Nat, (115792089264276142097004953053282318651904606432394820986828869744442562576384 : Nat).testBit i → i=40 ∨ i=44 ∨ i=50 ∨ i=53 ∨ i=55 ∨ i=113 ∨ i=153 ∨ i=157 ∨ i=161 ∨ i=169 ∨ i=176 ∨ i=182 ∨ i=192 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142097004953053282318651904606432394820986828869744442562576384 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142097004953053282318651904606432394820986828869744442562576384 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142097004953053282318651904606432394820986828869744442562576384 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=50 ∨ i.val=53 ∨ i.val=55 ∨ i.val=113 ∨ i.val=153 ∨ i.val=157 ∨ i.val=161 ∨ i.val=169 ∨ i.val=176 ∨ i.val=182 ∨ i.val=192 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
