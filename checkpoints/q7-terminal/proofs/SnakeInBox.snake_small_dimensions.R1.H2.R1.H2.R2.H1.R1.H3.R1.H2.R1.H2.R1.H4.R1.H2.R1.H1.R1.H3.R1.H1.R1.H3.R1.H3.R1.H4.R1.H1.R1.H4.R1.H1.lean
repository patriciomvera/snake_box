import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37935634227203) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926082057)))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 110511187370117)) (.fork (leaf 110511187435657) (leaf 7379454317793297612932))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 95118293082253)) (.fork (leaf 95118293049477) (leaf 112711552966797))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 44532435656717)) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 97316511015053) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 46730922074131) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 86321931657363))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 99516339626131) (leaf 117108525670547))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283283) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822230218758660702340) (leaf 1237015))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 100615582834835))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 120407194837147) (leaf 120407060603027)))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 121506572230805)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))) (.fork (.fork (leaf 122606218043535) (leaf 8191210140627843104918)) (.fork (leaf 1318945) (leaf 18143888220177)))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (leaf 123705863954585))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 8265006124671624741008))) (.fork (.fork (leaf 21442960056323) (leaf 87650737709102135901454371)) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))) (.fork (.fork (leaf 55528088969251) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221))))) (.fork (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 8412526040113757855906)))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (leaf 1368103))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360931)) (.fork (leaf 127005875364007) (leaf 22542605918217))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 96218878664867) (leaf 129204361732267))) (.fork (.fork (leaf 129204227498147) (leaf 129204361715875)) (.fork (leaf 8633913990596238000266) (leaf 1417261))))) (.fork (.fork (.fork (.fork (leaf 59926672416811) (leaf 59926403964965)) (.fork (leaf 33538393350181) (leaf 59926672416805))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 97318390243469) (leaf 130304007577765))) (.fork (.fork (leaf 130304007577741) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)))) (.fork (.fork (.fork (leaf 131403519221927) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 131404458745999) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 132503030849681))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030833297) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (leaf 63225878470707))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 101716973625493))) (.fork (.fork (leaf 134702591025317) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 105015777091751)) (.fork (leaf 135802505339063) (leaf 101717107859607)))) (.fork (.fork (.fork (leaf 135802102669479) (leaf 135802102669463)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 9150449853405299277976)) (.fork (leaf 34638710399027) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))) (.fork (.fork (.fork (leaf 94905178124557991190806554) (leaf 35738222026797)) (.fork (leaf 68723839311931) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723839311917)) (.fork (leaf 1564735) (leaf 35738356244527))))) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823216705591))) (.fork (.fork (leaf 69823216705583) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 97926090784102505085681668))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))))) (.fork (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 57730333745223))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 7181279307) (leaf 7181393995))))) (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 130306960629963) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 113813078204559) (leaf 1712209))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937))) (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 133605092925651)))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762974726248130400632900))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (leaf 9150593986187843141784)))) (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 138003542139083) (leaf 121510733373595))))) (.fork (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 121510733455517))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825364451415) (leaf 105784551419033653416149022))))) (.fork (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (.fork (leaf 53332689952801) (leaf 53332555800609)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025113761) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 63229100089443))))) (.fork (.fork (.fork (.fork (leaf 63229100056611) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 130307766132933))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455)))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 65428391780423)) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 9076870068535266394278))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 132506789388489) (leaf 9150666052579048063144))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 131407411962059)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68727060930667)) (.fork (leaf 62129722712109) (leaf 68726792478821))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 110016824881924623630434348) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (leaf 69826572574823))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))) (.fork (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (leaf 8255365235))))) (.fork (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104664576229))))) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 69826975260727) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 66528440295513) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))))) (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841345))))) (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))) (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3178765) (leaf 3195149))))) (.fork (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3227927) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3424537)))) (.fork (.fork (.fork (leaf 3522841) (leaf 3195163)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3391773) (leaf 3457315)) (.fork (leaf 3211559) (leaf 3309863))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3522861)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3359031)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875))))) (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3391829) (leaf 3359063))) (.fork (.fork (leaf 3178845) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (.fork (leaf 3457381) (leaf 3391851)) (.fork (leaf 3457387) (leaf 3539307))) (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3285391))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3539327)) (.fork (leaf 67) (leaf 195))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))))) (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543)))) (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 647179)) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 98965710602256)))) (.fork (.fork (.fork (leaf 9664323600) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 98966247473176) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726))) (.fork (.fork (leaf 98966650126366) (leaf 10603847710)) (.fork (leaf 116558836432926) (leaf 123155906297886))))) (.fork (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 98967589650476)) (.fork (leaf 11543371820) (leaf 116559775957036)))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 12080242740) (leaf 116560312827956))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 14227767375) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 16107044943) (leaf 16643981391)) (.fork (leaf 16912449615) (leaf 17046683727))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (leaf 136353669906516))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 23] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 18, 58] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [29, 30, 24] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [44, 42, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLL :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 16 3 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 42 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 52 1 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,151735020720142,46182978195471,81367350284304,151742536912913,362875617185810,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,50583172648987,59379265671196,59379802542109,332092513292318,340888606314527,464033908625440,340889143185441,464034445496354,464035519238179,85771840229412,376077273894949,376077810765862,499224186818599,19596021800,27651706921,23354118186,27649085483,57720213549,53959954479,62015639600,57718050865,62013018162,178140481753140,195734815412277,230919187501110,230921334984759,195732665831480,459649822396473,477242008440890,512426380529723,442056560644156,477244156055613,512428528144446,459649820430399,512430675628096,512426378563649,24430153794,28725121091,28725579844,398961164933269543421546566,58794086471,55033827400,63089512521,63086891082,34536232497912903700556,178141555494989,204530908565582,239715280654415,178141553659984,204529834561617,239718501879890,204529832726611,459650896138324,486040249208917,521224621297750,486039175204951,521223547293784,521227842523225,21745864795,25503961181,29798928479,21206896737,55570829411,32174977212080062009444,208931102888037,208930563919974,490440443531367,477245765029992,490439906529385,472846644777066,543218612277355,490439904563308,208932176760941,204533591281774,208931637792879,490441517404272,552014168559729,486042931925106,490440980271219,490440978436212,34536448719079703908469,244119770468470,261713567125623,244119231500408,525629111111801,512434432610426,525628574109819,543222907768956,244120844341373,244120305373311,525630184984704,521231601340545,525629647851650,516831405510787,31947657348,33021399173,31410196614,31408623751,33021464712,31947067529,31946543242,31945494667,33020809356,33019236493,26577834126,26576785551,22281818256,66311590033,67385331858,65774129299,65773605012,65772556437,67385397398,66311000215,66310475928,66309427353,67384742042,67384217755,67383169180,60941766813,60940718238,56645750943,302267762492004626020765856,274910391472289,266113224183970,266113223659683,274909317206180,274909316681893,257312835670182,556418657849511,556418657325224,556418656276649,538822176313514,538822175264939,538817880297644,279308438048941,266113761120430,266113760596143,266113759547568,279307900653745,279307900129458,560817241297076,560817240772789,560817239724214,543220758712503,543216463745208,279309511921849,274910928015546,274910926442683,279308974526652,279308974002365,279308972953790,270508584964287,560818852565184,556420268658881,556420268134594,560818315169987,560818314645700,4107749085576597702,30507002302834934255472677865918663,379611858025047785011482825,3723878398533908715133967536331,35421856170492501987533,290175846307156131593326799,295012731564574974149791953,2416686261896018120986900336850,394127675786517427570020567,295005647204103767823323354,30506011840789485172599468301488347,311907879299243541086212317,23909610725211147210974,2416152800,4026765538,6174249187,10469216484,36780085478,38390698216,40538181866,44833149164,3490025710,4026896624,7248122098,11543089396,37853958390,38390829304,41612054778,45907022076,129757137703165,129756063437054,129756062912767,402469848453376,398071264547073,398071264022786,402469311058179,402469310533892,391704363136410020340699397,391706724319651455163306246,31289353326164871090439,33650536567599693697288,394124871286943072905269513,33945864629959086248202,472847183614219,481643276636428,468448598135053,481643813507342,472846644646159,481642737668368,235322603573521,222127925072146,235323140444435,235322064605460,508035851194645,516831944216854,503637265715479,516832481087768,508035312226585,516831405248794,25962752079897299832976133247766812,2337514919485463383937099796767,2476167837747515523381427867937,2525699946428766109927489311010,110874169635,86178107684,37635807919851809476904,379619974628471217820340522,93181881081063554290827707446968378520659747344685,305892768649057683332469039,257527913381994995692802353,2079954478262363281442927644978,3179184782133857213496648732981,111947911479,110876397880,114094936377,461828554846805744978694459,461828554846755158853521725,473913975381508598435877182,2476177510334555939557612818751,494455678061052546466844993,2525699944067294602927847412035,3723878398829110705291095970117,2476152119350389026202514690374,116243075399,2416735832577565334771339530568,291385511383846930658562378,461828554846805749273661772,278084965896596592349352270,2228553225847193157073919119696,3268312835528038054057002471762,291386101679666085457367380,102286266710,113023684951,102284235096,110874038617,28042366043830084112731,102284431709,3773395991840173693419877044574,696981374102783336584288512231770890441055,110337495392,3119763651097492908273139454305,696979375635865440794415236090395668844898,478750269027835068952154467,484784271504135513069195621,267197991683150166724317543,37783490022612003590507,2535609512110016986025940717934,308304126367774272855937391,162185370026511246986551563982979010928,27747218134252147839346,2535609513438380717716632736115,3783299521305122794240196153716,470287788290532664729211256,32616671994013257273722,67797605706495997883648211980384342398,309522645683378482124132735,3070244840157428127491185906048,24015571433298488652639064568369537,302266581756288517379789186,105505788291,3723877189608053071708579172741,461828407236833154376339848,3763492480381354750471275680139,10304702164991478401066422056653196,111948763533,309522645611327497235796368,10304702166201142054406405964435860,37783526058004213338519,102286004633,25475914823453546451572389402186138,111950074267,3783299521305122734857978089886,309522645737421677652578719,2416724951802412891149093212576,3525797111177821447951515521441,299846219936483630902153635,295012731672674566863458724,3723878399419406515654096589221,46773449806549502104435078530350984275945695023531,2079960525695456527984223687084,2109671086638305654581802668461,297430878405763610013012400,2535592586705838537843216519601,3169281252668854067275066937778,2436495720376259463441191571891,37634654943360616010166,114094805431,2535609513438380711117683921337,309522645683349892941975994,696981374102783336584288512231770889916860,302266581756288516842918335,37192960000856571285954,309522645611314291016176067,37193104116044647141832,33650104160455031427530,2476152119350389026202514788811,36602664210315653419469,24339961175909654795021939850645967,101212262864,30830530399284500837764638853992913,86177976786,70456386216624323759461067773664432598,111946928600,115170382297,461828554846790351815905755,3783298311641415349487571767772,116242420189,479948568225676996370371039,101210690018,479958604479581744309408228,400169500385016218778800613,70457359891139638563532955323616924136,110873776617,3763624253738522702411986768362,3733781910583005487027845075435,25475914766627096899847914417197548,696982703574227489305465605738508566008301,308312981777792938081489390,30506011848043778176258150432543215,2535607095586705433272448356848,3733752895034952956850416652785,22716853402797709424417319644860915,295005647204108173386584564,114097164789,37635771961429442105847,2047375332365407694500056957029573159162360,253228318989209752806616308309103350270,696978715322273227601225813210044405649919]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2017391859837868469216550035717508515263727945594532665790097667066605575070320994637768461297619419494815594743669552714367903852808026018578238838664875379362704147509452776714772520317424459390460318942516203672036718776575641657596693563729706516663876981112526658360596233640683237671142437954636336035353197057106952748783666903335193196503406603292795859110384384480504412944328903383189087867029045339851134914086573353650213427437421903157631477465309399273099423467164641841444700530323866698232689692609522241827222390356477440794312113102394972152416670297738686100080635658085490207376373473657425679251901755011153283966622716535876287427509598345268448493796624693225930403045055468465807108096942235793002919268194376596336319105381519274186243116780832099910980067394813606085061050688432137303067942310022921505938513830884484838871538773038459219285201423585613015446947458930687025584501997817157800804637125532132588636133382853101969842691836669195001607629362160429502606556685678467085813063559838991320184326223256938107102159994820212820400342568382195381070392205324827696075164241048407343781182077373163084320311495664024654150291605082139838391234958178668555330422082517819202504228047022139549532230769618665378980417364839279982874131763130189052146195430034323777856394709872285629033602783125121518100244062946009139111320296819371805264131628314497682225858359349755147250237277802737986051621872585916818270184073959276323558091267811552346840719666912131696714258549549869799582924935417818633534772515209735790317598960718190448046603097863175593850768413937480829376935809877854988588762797525927521952026139448289844095599122033152765059065644037760414304401966711323203982392789462711145554465222494443443282008021216190349560959754122515028102322661274045330991312815942547570229933089211072250545101688379448051478466805559203845959715937277578479419391573519650257100903610206821245351512357678180814306364423731116944169366401856643972085706114751533746090089257055651673582152883106104123871897282315914443756049369759799036479397515443706990500010915904198888981335571905681970893729542971071154982556273124219845513721079408823360736111719987591731591540068371905862172135474424188013823320060079368947599940507114894450807059151083494532077618204021048139477739969465425387652657444336358978492435131563887635765483146005042798074954964411051015200419536622936950746312760998141234715376764322398910060055425010473722241302630525643072556398500498616089919240055008980388674482525920948196892132529426394256080961362151122185363286153679377378558347238289662328626648886439966299912036750648345090879488750171572664274405274072460286385867225177455402087533929308060453295220109768192257365078153788088107534655124768356149592430218375530433864693810719081404331340263915955751256228946753762942640325510201482091706871002476023138426751272562611615849870870511796860330630108178317713759907292021977095858358303659726476910416288180637824453217529553713907237759768526472647309483684817782519158997891312205914874251749557163502852653465034359615067868602808428668637559438449581262435706923930449428350405212987955662419320268796811388229873284462108573901355584089682562662656961737417940046271612241641800453135697555819383881868774330646029358484760890284306241360730655059765720494510369975315130729608386448395081467826376373384738700820161764853848254153109534656721385856305800356607422878226729990093325364517530564825781184944521220106884923514466779533888446183793053500587358569908141557692505795105385543969365375551517926362679378860917035199790083744981793923616702291188440936337797207336998195186442485509853148603709464474222690638354036837338533524786638435136218876131216373118009369071638840228931294940838337474562791633212292975314200970070579821232600710933056452948025401908945561925200279305275798619443035904745636881415218559057992344533991473234045797544018005254924485862486012270140096214723826325046325417892120368250958970425006738585976912716170847700246641812096098799590004142327278510732758073481556243838574647109584180170495927712847722568837519941495898877958701450512367212525961532343199968009294196859435149381300999570311870981384663358653279877986235457369746846775653799976706509747102738153833282289398996720254700529974094181597609660100139660706653539955403273919921127426)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1257898213499594034883698889220,3723877189608053071699988222470,3723878398533908723922275439112,3723878398533908688737902825994,116242878987,28558900509164714169729300489081357,1862074615562820714623477649934,3763492480676610742045980365327,2436495720376259463445486866960,37635645825446913348114,2535607095586705459660727423507,102821302804,696979375635865440794415236090395400507926,2080014525801965732134944946546010033033752,2292419178002394448254877134422637060821535,295009779797226819544519202,3763492480381300654491941311012,3763492480381300689674971222565,30506011840789780536712618435154470,111947452967,113021063720,86177518121,3763492480381408776077034000938,67798417171261757632956485501488140847,257528946742000473762337329,257527470516024240295744050,305885979580639835958940211,305885979562621034839183924,114094019125,113020539446,25962752060549764298607203038302775,295005647186089369313841720,20528274693986792055417305246896697,109799772730,461828554846790343225610811,30506011840789780320504639868670524,2416716485041508486718147039805,29856974723799011120428926998319679,24015571418791378817272311907095105,24015403004543193405155310282773058,3723878399419406482655862362691,3109852876785534289526578057797,3723878398533908730519345533510,3733781910583041515824864039495,295005647150053944082469449,116241764938,30506011840787714231125196656087627,3080149569840360739476367479372,305895129976429694563029582,19960278086147424687431953821438545,305893801864919384413311571,305892768649057666419659350,34831632655246777520728,111949288026,156867484428278604078075700368811659870,3624823851101936661010415194726,696981374102783355927101626065837685215848,83086648750900355681845256572353122922,489630011036498777707057780,3723878399124258614864468775544,19472846508453524797964714687369851,32470161148251430589053,2228553225847625515833628430975,1377629194593440915545604265296652741776000,2047375332365407684828060050160025454383746,84415795448678549124518348053125010051,454574999821002989960434309,379620269776376397172642439,36602447773617727246985,37192743583977506771595,37192743713720954688142,10304662526724177974439851060400783,84415795418924466409405199440967668368,304674690433802035743036049,696981374102783361978372380764608531010195,696978714916565614411619260651752140182173,696981374021574484519590694426090201551536,19959772940113096557003625862894259,23909826915584906826421,33649779844097590301369,35420667275173707649723,36601258895891119215293,20284846164662158320711406885868224,23909718829193849737922,383168100815253521239532163320635263188547134939370179,34684040540910610682565,33059484033738884518599,4540129834176254670,23909772878986988360399,32321614270791040504529,25962752021863695295038104890938066,3763492480381300700669818606291,295009779797257605867541204,25962752079892577412450068075025109,37191554706249824998103,3763492480676610709047746138840,32026394321216353145562,37486702611429177889500,470287197922664710911759070,459410703171527897864082144,3723878398533872701722326569699,25962752021863695295038104085500644,22717170333583424789525594193957605,680637185043761743939122031412482794525414,30506011840789780536690616122512106,1125473186451626877995780006771354576774523099680019189,304684728561435151883965174,33060384698677232177912,3773396000105323967916474635001,85080734133505069652937873131429991164,10385831803405642649062245852812036,696981374021653709050014098948264025002757,25962752094399687247816819125555975,307100071101152816676705033,307102580236693209667310346,37635807906642369123084,33945864616749645894413,270832296512713941435519758,291385511383846913747129103,278084965896480041432453904,391706724409732243803738897,3763492480381408751883483222803,85080409446555291025279223808734008084,85080734133499024581226028607584113438,32174472690159508329247,34535655962384952005408,29517817271173190390561,31583672463447323906850,31436639013189729227555,305895277261993566332424996,406215605132538870822867749,340930363327552033328272166,442485446296811935570006823,442483380261475680100225832,336094069753274360757031721,336094070185633119124132650,324003335781555780356018988,355439244482743809409618733,423142632894712303955415854,423138205676134613663028015,308308554216915279507526448,2505817944724565500779637281585,406213243949297436000260914,2387028900330672466727415550782,297423793973223807016080192,1257898213499540007081870234433,3109856503562975099229216084802,30911660032861337989466484223644483,35049271596843900279592537636475716,252583825181264243213455123230047507269,493256788495342665231176518,493257378863210619048629063,4278468280955347790035913347912,4090296556919147956344774660938,4209114615680069486109910995788,4209143638755366494641562391374,4129915476241102157048018441040,113023030097,105503953746,105504412499,475112864947218479671546709,475123491568991181428036439,106578023256,106579530585,484794307758040261008233307,484794898125908214825685853,489630601404366731524510559,109799379808,109799248737,109798986594,34536232493501704016739,34536232493499556533092,34536232493498482463589,34536232493503851500390,34536232493498478465895,34536232493498482725736,4215848693054018409,34536232493505998984042,34536232493498478334827,34536232493498482529132,282920816586772556335223661,282922292578601187304149870,282920816730988899482604399,307101694414609308857602928,282920816586741770009187185,282920816586820934847566706,282921702282790828598367091,290176732940004500411257716,299848139496921533809169269,304683842775380050508125046,282920816586803342661260151,282920816586759362195493752,30255578934535570723705,34682797512225863111546,4863988760683451261,4863953572553266048,347484333773699,36602663928806581244804,32470161148247404024710,2476171464820122279044031419274,423138205676125802537522059,9817716331555491812103613364081550,2505885652097600298778958631823,4169536812676645655879899419536,276876482852898319552910225,295012731564541987458782098,19797969280834683930549271726265235,98525483927,2505892906980809614469024879512,256316183369037590762754970,454588134028921648417870747,388084079742198385351594908,696978714186151233518144552314551376057245,302264220284781501363098526,302264663006639271734514592,2505873561363520463010705937313,3819512132756706214,25962752096817538851023880478266279,2416735833167861145145346495400,2525695107773648276458404778921,763345239154424281661693725914047674535341556850955179,2416739461273719756116578145196,26043881732822558899625518589285294,20447046011897116604632826269275056,308312981777792936201655217,3169321156518168458377012188082,3763492480381300689674971222963,2525699944067294602927847084980,291386101679666069619839926,249913038346299138246847887147439756217,295011698492852656843920315,460619628919076135833965500,696981374102832883205835612903788915725247,1377629194593401295419422526826369738511299,268409573888093161519682501,1881891329073773311748234580935,35569592490168375710665,19148912353176656261485665282659275,7789386226211230127458306797147087,2179039251643550627919248626640,207959150584452423773197268,37635879973032500040662,308309292086678227889591255,11374741342903265904642054131133418839661319129,2436525944407211570107343934426,162184964348604980624268238839980659676,295012731564508993519981533,2456291877425353621063954338782,2179001772729533281170834887647,164842121859851768576711426947410301920,290175256011325970941252578,696981374102783355927101626065837685740515,287752387290192794472387556,16950613574683404086865992612748328347095569381,2535592586705838537851002164198,83315049540807017343475764127626766108254620750827,625367261009063525255533205211560501327004936663739599424392991724,2387033735443474937917381448687,3723869935315049452601081598960,4288330689821401220373073368049,28883300214535773545715035251446770,443691420259010822885676019,469073843767443327503438836,2238416850724273468736130880501,3723878398533656513547049145334,2416720116099134432634810799095,24015571418791378763220315990955001,2416745504574418062178744144890,5709682307679990462751960078178052320597382140,307092543226093552830649341,30830530399284500837738250306491391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5734611880834424443581293852073572888519172854983453760078044292789264136556049566698634117383399324262190305685854938986786913429877731690009326031894986352583821511693757799722879763267685272614011960457295681388693568807384227820802772924945419698102744161179817505409143163416400062777886538896441680486696441187274198820931258740878603798251704311017442614442462198116059234098976704298530547156710620708750096759985807974195309664932344010785687930869149088245073072375634079392406182884860056575199630245060775950674556134075459256570104247784402156385748562725223656461465056213737447346670281190591353544536254198056054589682987807008099788164167222664221966292453638054127525774052819760329478694348259968625675666103204529875605761287278640332030002190972170348505173042262261906636775182302716733577500301736458050682423501993797674513692378500637337616594272414074007319139039480315114103745668916495497842584458013251866874804409373965107643474097164117938800856683380831690903036411281554480376769826710689896127462784626427553681392812964052421670338298536075408499873142195321060136533732467493326307582793655657394970358339944638116413948312369612194305856715033507379835195369971895321320772938785559606385234569325995182361439339248584781191544772521022836004686714563964019891492974143498503224553865134816966213260535398416734306616690322121497322216691355082508304236064078186118959204287955432202469167711705336136886963943914691843291379251872428664656257922670741852698535115425611996977842737653902897672628027618099345901026932336121458988705490218518048108509099858639432867076934491272628711251109203358947256155282776012400337121673614535326738528707221026812253876007511346921908555898434748821249619573756730778181811792300224946042080417816682907518817342655239017665302371694220295005852171148787741220742750243859936716103903231976918164928026102238804492271921362005945510790548518911028888661003951885706785944798422696190921433422593964936509127914328653181982884066458945539295770826130257065473723279801824711270639108067841613504664260067955028571466339939837926414167119453683059449338071121618867871929873697835852979363282712006866392023352449954658389918076034338059212740553013802265264489584485397185779302200795150225657568796323327871033617222793048800107543387942936012658640407685581480892511814148012982112531125263782230371892280217591813754670691610788150916464311547762907118446517252268019223420126204326745599257062923568797824793945547002892909964679322824985997720576259664164627852110472676132078870856980929552137528858900469488277871634567123975859861649709826725485839219623620979236735169822567754548872465327320297229550889817464582285383692386599316895387193108572703872652167726510787831917084126276152724397590565772157568798994605292997491228500138971714294556669152304753159905942211638639637881354734274578043818192337181815851670333572524584887841822390253447017021647171209878051123056453596524040724713531955878822644747964493974988619536794102818196956472065797541890407871230765512495580567795471698824002010245513335100533035384323266169375339500069683005287274964297008829362699750913908359198425830711730927438773944012460761582289073331352055813335112180116725761147065401455311385519081291481593339081569598793582669147153471628079547953013926257334091203462571300943486488514881241746890245032732754098984881481210194220308796206522930746104133251838173566895180762115076431086037051896897086470483486700092685762340903024741046634357662983968382139458961248905234859743294486752374856469566448355375292650030802060249789057515600718809748966326898029243368469984563753586569007971304137560720832722756662897139428119938751133850808167491953002890060062194302343685897389620021069746388200111730362054048998817890448643877796428872774054011242392983537369273600310858024696194548584411812973024315836745102116173623560318826390964031634464048372)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480381300674281539539968,29856974723800044570495395517993985,279289906678997778231399427,270832296566757136963965956,221259991525835109683565578,297423793973217209137468427,36306615475246240863245,34979242619030280311823,37783490024808610927633,299847992139194520522986514,309522350535433726526886931,305890702469599640033039380,2337458098201018016701543388181,3109858921414632362678089487385,2268127411667122595333709861914,470287197976725500236960796,357857391305911442713318430,10223433859156517706547049635320864,83086567542033778560863185592665510956,25962752021863400093065538874381357,2495978505300808042925529109551,4107742508908418096,213351479155282403243602101392794981426,295011108088942715088802867,85080896432399607344587011642351162421,270832296512590794254160950,37045314008291889779768,295012731672674566862410809,508976661703661302822212668,32911838036754411623485,2416724951802412882353000191038,2337507670653596706381431477312,276877220776704463463420996,3793195785555478722275456652357,162184477412298826322712789422541313096,309522645467177110828192842,1388516896887678726222996641882120607732814,20365995605281247586097345128961107,303472260534549017392714837,1350403942564537833399225782042702287705186,2387033729982698209565729756275,36455018197933184128117,36454369571811616822391,34831632655242214118521,3179184781248089192591434486908,152878501950680362224379151833278649469,230931840732585301810025602,297428959638095568348845189,696982703574217583366856150860193460917382,25962752021863400093072131648689308,691536856150918650112532729344155108447390,249913362330033684449547792764007027873,35569592465992276481187,628608254103506612568437919512816461300472569293975172124856489130,309522645467170511610942635,25962752060549764262578405214033069,696981374102832883206426034821534257517742,696981374102832883207163850541287111136432,696978715322273238481558189741706977776818,2228552017806835285577062618291,27156489905753658496182,286549217611329494784152759,290167581445112009000785080,168822178809387606603971444087015478458,1862070986719092325309359887548,4209150892753006033583738459325,1252388663348245354536776081923182505956544,19959772940112653781115855713047745,2416720116099134423836301366466,259947093583189105867265220,276876482852898333780481221,2218654543006877775699351737543,461828554846816746537981129,9612973513974780909763491410909780671424127598320796505291,304684728399169200084915406,30506001937269466199600823354561743,28883300220580402643788181124977872,305895130084535885419648211,217630557141369457171109076,2505894114430313187461467608277,4143813095423579350,25962752060549764298607203038565591,168167626213903181131345639724951934170,388084079850297963568534747,3773395991840137655824617051356,304685908990807507532911837,3763488853161210035830299432159,25962742176372263129399068762051809,278086146560158352881685730,222466703393909317098968292,304676020545159103629890791,74445774203715787254945616538280203496,3783414369257986177419018441961,493260478438632557954405611,5709671416650001251754816520731342320740635885,2535609513438380730910772794606,85080896432399606900892277393736373491,170161873994432792411841498273443976437,308313128739115228325680374,2416716485631804297076852823287,257528946742000473762338040,218839483177187659347858682,170161711596501843242270540642640172283,3723877189608053051911195858173,24339485793635942417321298967958782,309520579431856254428026112,36602664199287515419906,85080895838114635599865756829499790596,80427462424200768616662332784906343686,577178715886279451109385750502753301632264,270830820106540948193809674,270826097397773511752160524,3109856504005751019983640270093,37634781048553328579855,24339485793635942417332290862617873,20771713137714582828477245588116755,28558900518836120726619945607927060,20528274693984430872211060702745877,195868859370638004830999831,305885979526585640750290200,2416735833167915194939288622361,20528215254729396253992505972135194,305895130138592277502956827,2535609513438380717724418381084,24015403015424706445376282373133597,28558890586300848794977315641627934,2535592584787124941598610724128,2535592584787088910602568504609,90473403682,302264220284781517201020195,2278086547882454810214640325924,2505877188731221003691586098470,2515800053039407760213662438696,25962742176372263129407868882031914,2535573241236087292592080786731,34979170576848733148460,1393965405119976311995195331660775946687794,37487819466748268156212,615300976753017211059428764651775691265334,275661652363574724636480823,85080490189924980418096507144166085944,2317690957584861546276592424250,1388508924521857201070836994560164972959038,36158464879360094442816,36159653829664943248706,295005647204103770776638787,2159163296044854216528240973125,74445774203715786664649797383481398599,960849642111876933478133627627552865785847847724455268,2505882018383210803498817295717,257528356446190115056555366,33797732162838648165739,85080896432399606901774991719746803055,16414045439516299805913073099222574590314288500,85080734133502650030519299188020516213,3723878398533872664338930374007,2515785545929374127323915163001,305893801954967166497822075,24015373314535170207209913720804734,291385954213784485354706307,3723878398533818623342425707959,3138925056326713173724117194342612265798562028425484375491,10142403270453787094221273487939012,696981374021653723560518189300762537137606,3179184781248305345582339823093,3451291181373095119806824993674581766683612281711517831771749442950650,3723878398533602450560311924219,196734181740043683186037375757038949884,307104349142302925967627773,2139403405589468602703200949758,29856974723800044570486607210616319]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2291786817905297681579567452297591392641649540679480844671054023544071050811727814865035857491424441347308659699903258098859163334690781405388399672381001697626583455339746459737442119490405101425087183924242721567559876436344726131237589916334338685944090297929368168358428267623192442461170850714315836696336213398454283168306711702292739338618341568717556315132301611562933305808396537720498926767754276955852901471771975287846865426699624432804280366919962020278548627389344567318813337784119283651858844020679390916478822511485674334963247293809823949801350529088160234957548763051913014233004496113278610704377555816398556015043967679757087870807528770057203836223254706098093580694046346178454670890577571226356756865605491379419251174366039583687697096692249476492631435933334840112533638789804565759098514864982604497183202194155148434297620148625482645695602232750480502732504288219245820497378421771041360181252642865467943910634805017625794061780701516878952161465132238268625552596849933970646686762961480460783521651459169788236433481702650581723273978547809621435118957165888804526391079273638168112442387811101680891299247015068740158984779105674172880930382435772743160268307978554924796377090932087861778018358554572591922170204350941993565610507897827682028708671560858378364414284071311984223241689359484168719995849538844899069083589789852380607936679757680712381868582952835249426397465922295823110261831925550308323001429842340193185058075772732350528343766351596338159788607695996106764896906620362384564266572553452941924421654054108178870804072747595088427506522107356157113757939897427937581526651368210764431254367899383021591182292092352172658979593782898751964334599224034947036295715757990260719904930817221467352702357374807816240045731396268821678218000532340734745920868622318300555444053283748443778202619567234065085601349485478367621338104066757994409502699191225487317395533723444385302642068631021418080960430317616098883628143159953807209640211984963996159807007691705972894202592710659066476630488423472256477129893702170807524740730532130016952456347238262183965002398058960303025906165177143866424959193741656722601440449514976543894031588133516380757691267355984070740643147166146020201210821655114775651319438193852665592310281860312072821614222109362580372737982906829529098195003879742115262559020363878907055309116598959855653074334384483230246879096291791895540747848487317828857309194528943684090162254943838120176701850537487798192461035863710121204721091796066427441521511733349516960322155617350166565673205713987562837898346147678125941122139605102192707248139291579008899672783239668678253371138413669705886557599382184925428839280479663260454989441654454260789325783893348230876896335578689467564348809396108086455387115055459374360849598816314935621720202979649232483699424011559831553955840866895768920005839220532014115682651377540727416660656639093975289690797777829493916528012542952981828355444547821302673664498043508483870086014097825423624300146411147793845450314883517786189357468739611021201496306522629009185753593030048526623657535582058442875974022632956583819232302325458812148586944458892821112308532973241690157925423278289201572104349533090038134096428662351352828704153989448516040077921571133822878020341278507884377551071577255670728039547652893284095956482623005566710020829919451853028859572832559129438955163637058528028793601809824580165587916931707138812040266602980333883574597489096612050601714799742379913578597279676142753645055590548204)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3644650234838800546445638768128,305895277099934348488611329,34536358631675202606595,282921849910714049795429893,28189921964418323650054,253908023169185270478725872963636598280,196735561181581219042491285537764316682,3723878398533818590357076350476,33797822254624552359440,276871759909884328860096017,295005647150023189973276179,34387757706632512017940,10142403264407387631154403240318488,6179764410998425500539927933630945143449023619361386993193,299847400960540079474611758,50624630054899101700423089632304900692794685006370792253724253,36602663981589582616159,213351479155282402505389974711704524388,299840317068524611945895527,304676020346983128644851305,307093871986212386994329195,9244743501107886287295524361774664081632241755830385645167,2386996253282290156061313078897,3882326258719940343936451810931,227305210955813388692919925,35422018535405181605495,2297888753102746234897924626041,299846662153929443692811898,272040779520379029367166588,304682366351142062699189886,270824768637645866464056959,37488324131594596030083,20609384513268855931935374398494341,307104350061043847020549767,307104349556640688754136713,307089591747032948176328331,307104349916928658944431756,27009258215739741574797,3927605124642084494,423138205676002656429774479,291386101481408728894674576,35421856282648058959505,218839483087098073005561492,308311653558191823258097302,37340443892473248224919,305893211515041618639328920,31436639006588096059035,35569556421802632582812,195867531151017104168326813,47815762257045511870110,2436557383562918052652147775135,442483380261466868974720672,459410703171512495842432673,291384330359841057743476386,308308554216915279507199651,276876482798848542256010916,276871021877967608932832933,302264662988605082016061094,454574999820965605759784615,10385831803403870950976639739401896,2436495720228649453464509322921,1238086335987392001253194372778,10142403264408715382376749642061483,3525793483957514632296224036524,3723877189607999037300553324205,2971128636475674098945734383278,1267792054142494204109090363057,19797969280835568923860868998010546,10304702164991478743359784409110196,20608176124192823071773857920718517,9087618921352024811390322480584374,10304702164991035931339861804750519,85080409535713575534448336886492698296,249923746626636680276808656936198346425,83086648750910034172654521025814075066,84416120135610193864954839932163856059,80427868191265308566993721445680715452,85080734143412215417198796830121137853,169496691514600756586147933799960254142,70456386216586847059251190246918002367,696981374102783355927101626057038639699648,93181791801851533230707890896156936105189513041601,128617809089700860333219428829049656055407378110150,307103759765233473282512583,5709671416650406791040807536877809832194741961,305893211515041621863798478,1328619227943643265179555042191337421215439,29856974723800044516414816594990800,2535607095586705494857716995793,308312981777799533271422674,85075865770822369042751486915555170003,85080896392752877563080789304779511511,2535609513881102575485661976280,5709682305018045371774806403559969778489824987,696982703574187846202461666431055875577566,691534862065506381993547226121776928298720,37488324114002409985769,3109858921414614328486222698218,37191734672094975071979,18986563949502088876863268359476972,37488252056408372057838,24340129601038615233457584094713584,3109912127876279968501304202994,3773395998924552176819246733043,276877515834509061624370932,696982698705854903083654755735878830331637,35420847241015636301558,307104350925728376260302584,307092543171918399801235194,37340497948865331533563,3783299521305050677263940294396,249914336579042632531460572692985714429,10304702164991035156725125017769726,20528136026566143903664188363806466,37340732067853147477764,307102580236699806737078021,430393531643407235837728521,305895277099855183650232075,305894244640800547561445133,19797890041790804217986280237176592,265991427046897935565854482,17850550900179861893186884204631828,17201266186720526109506817352963863,2505892903733876423708277282584,19148912353176656261492264768345882,296213834703536110908839708,374785747035486605189781278,461828554846755158048347936,162184477422205975480490000767195977507,2079954478262417324638456092452,475121129304775871720658725,2525695107773648283055474546470,2525695110135119790055116445479,2109668667901276741984461395753,309522645611314299606603562,3783299521305050719057461843756,37340209683300512241454,2505855422014891020492617422648,2535609513438380704520614156089,2505855422014873001692840204090,305892768648965311202563900,1388508924521857201070837084632157520369469,285340734711847580704872254,299849025319003227543574335,308308849382854663074551616,309522645611292308568741697,3763492480381246611295070230338,3763488851832612105955277444931,217632032502421442363266884,379621450331966117467985733,2436525943521749829174854391622,276871169560024181851690823,2505885649293406934004113479496,24339485790008722218605243905120073,305892916078840100493891404,1285062420282774250598464612253345570297681,309522350283243135798515538,1862070986719092312114951919443,2387033729982698209564119111508,309522645737434879845341013,20771693310119853244839845563963222,305893211316784282212996952,2505873560772918304522170799962,33650104048291151484763,275666374730057602871629660,16771401888260292465008200579203912894803908450,682521274089744609681354678340092832557003278161811299,32322569069099636365156,31288920806856328877925,37488252021223999969130,2387033729982662174168150742892,11151684884939399669579480417872236799989356401,36602538098514863560563,22433835080338885351285,35421784130494945859447,3179155757435102593695609919353,191032712487444641209063290,163512407106055497606972960848680130427,307100806844889060970698620,696967412583903371714232239643079863736192,305892768648934521117349761,308312981777786339131889538,116070898748993955215153028,160191122404448840477079314320279082893,291385954105731089848113040,2971186667866800910915966474131,85080734143406172115689785660422920086,20527908196026019966970600576489367,2505817944576991548189960869784,275661800874408003436156867,20528056748832210384516832245716934,309522350085040771729627080,28272963877838476389481663369233164441626401025010606669578490398943156199,483584496656866072398338024,680645161303914856551857507570656378984431,23909610736205722654707,2416716485631804297076852037620,2535607095586705494845100038133,297423793973217179340609526,2525699947904541684425098729463,272041074794409176534128632,3842681952546502449131768649721,94229993466,305895277640419080329861115,218841991718178110843492348,153841468441594221685322041779532355258617078552575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 213716679127396219170882818458334049737791875943276641656337156653857129843020799683426318311114559898116867351203063931727908738054031489065115339612021137758706442854050236454568985459049856751110040694755204447885532855956132948082985392835700759581923057850694496125813661664246696366140568783343847254943766837252026837689698292406016975275940385793315895372843183395027124553926094235728651097019986194702815044601819272009450860308878538015769783951568064757538062292781120827454650223879545979464081338284543279527429322141254200297743975059431513219037841524724430753379011550748437206373896889009367588189930918236760270193207625576130183251225717539797280824419788161597052691729586146608375916896264763863703206217862092300873272718860400209849075360492257459225095835519494736456349095743181966322848933957857701622066274939898029626409686321194493369353913598618801221272370320609772075911820019006399535971751537820563359006814344136069043850566660703176837343704723154897691306365828535694774714058443236074768469525135517414142345687942763707301056003905751242576089880100505726018992353251884258396994317580509733674874987986464289698814344199210184028365876184743864114288616159378091037015453008391426836586299973796390370652315140057043301363064641137077269911163990694543688095125162099322600625986465420228891042078000595276420986423531799560736328921009218130234490660456622369808857615612572739149281460017210776173012988140965437053420723537762408642748394210443126480648627141670748338535959650630476351400239641771817529424191228382214184102141649997083186234447474860427443047572849226744089295072307079245387138869111452103408598696770264929215222759740190499220125944498285564347646978474733225773072183952565745621810814751981764320605357890018854342634137627976562786546626362680272989352517846839401230150192478708794973232175571869643811846384171860167328597898935600998052451566595116379179419151339774722226408106848976186416248251652639707178530874980344480580574772822096208183336511197577444647267967823720040464252097728734654183815679297070184629071280006160354914376196381856747742456955388725185324616742339697689551328789496310926453126772957764478814765483728070880508793030663958674608184432061637210637583530173466846078725128906591439440915208378998262826824967265249565583691258622979658254094203909850944007794242506921928924859318819166902919966413127949038810838054947058991305196428381636775195490240977910779501623510939367499447713674035230905725856293473046999183919614356185621687026762320596685248342859184384220873891401292609950171275479233217522645494978193131667741118530619898671244148329902194880200821881200722914547846375388534356449753683260603205698031758279486404626336366614491461771264028558259186623429373415308304560499973009312547219686379814985026169966694894834248308886599075386854262305366773197407032648521019133517661162919344215576096527650222980431143847710088477694158821203197657844506949794502804722006575644560991982942934883409761676429255743591391699142832143129696463925565094626844570434763512886743439256251757631851112624366261850953705010966876873298302564897391806408498867447262769858354085103753342123372206405857000844159214937720944013806144869542829843990883748131943606021588283556681518274757756145324591273581307950004364337511843402418679058212682706704102523570834477017291844894620034787517739470194955807662790688682540297791753132509407877651762107169157965413855235968591277787435552539023426313107929726626074696342370622671872764038773567871997919654328693679979238644519744779744160516904509933286326142107020603726008332654449516699959705928)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2079960525695456534581293455546,309522645521213707139389684,3723878398533368230394339825917,309522350535468914121021695,305895130102515090966092033,691534194205847541662525761989232958839089,6277844106613027658941639489670838595210427346358326630734,459410260377623521054333264,309522350427345129734838610,2505882025615091082925696227668,309522350283199155333405013,309522349724715414117587286,2525699946428766116524559079768,2179001770811017847712174938457,265991427082939928335194459,11151684884940129915589644085357694429702887772,2505873560773080484686289574238,164844150140446770134434710692234762597,166838235523039387763835508649670711655,2495970041049237317456345569641,2693850619857224027070871640427,17850382531872038398223483368839534,25962752060549764298607201159256431,2505855422015125207673240852848,168167626213910435128985185269029706098,1792746345404518699062519863668,83315585216033277548993429352652483041401502701941,307093872184388361979369847,217627899927345770741668216,36602664190497865636285,1897366487754936764654965756885112065091248967054136941631452568775134203295504873,305895276541437417162709482,17850679645947489401656219202361837,295011698492852656839760366,284129004662733820374686191,29856974723799454220641849069541873,3723878398533872686337485445620,20528254874854692224452868943124981,309522645737417289002293750,162184964348589262374589562671094471161,2505880816246603743882976434682,309522645611314286985976315,3783299521305122741461758974461,2198811232685460106325825198591]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 496167574918297175596561904594500979082810221286050390535592763590619081936038354791319500173721340732318542456275775156466496967509014268997627030769523247879205203573094430227704905627040267640764106202980009019867039992658205469385994298181381955636249756207877271438435515258583981983825600830243005598319455937367745804388372217984997158144758042883135396958258911678232249845307977081767278476950767386985028951424144783762585484403407071402993659293279636427515710625367520670219137417613494710641751862599168199400584426499754216368889671690765845848302557804508646824983867090649509591514062041155468427520869914646365301941093053318578164291856412939549561890759706718571938212741862332172800911082004210025284699860270303132788421163852077263476645505969288633538327370304147121298572112932975349563364995604478623976001126944546720533255385650641010553599401780715301787622708883413009542833504289775560782742357520426809041938436387530218384052512982468098276149436393602084541203860156398498385212008708487575596060411468851196734344337766530186583284151780569876598066345996665736023512404492134562357153123085815098092010643836803903943210708008647886616718780444445728393906990436706629214373177183599469066578262531097111510706992552913533240766448428846635260659890478936437875733101167422559871097629817765510307830552396883663121276371500558007236587704718391410481060316618318641747541054635892731280686435729529946712027215780390167426146004854659140238919636334499729219718382430471525639930682764172204271455984371577816063247544591509804710775152049025118343395378577422358566224718786299261088811484720695318379049902380970298754884185083635628017032874771714496517266044456910594840164827305180530343208358552676630198265726626837015764729396567494235560469239546792518877955090526129500179151089073737619230093486461547935178940968106725732898207202819035804066625660670462614367820698940673380380835574201131991403385645694009529421177479518606719670864470957776131392076997328521609131195162476878239823545713684849309907551386306216585883972170442371710106636173509209390206845070360817971662386598349291944500527754554220263653548374944410022055211822358898690460420542325787031757012213983312917206090274473219380183025369592122750531235255723873925329187506832114780784560226858597057903078461633502270934406365548365995970172273120305818644370305684946296920810522505002873172731519012539103141184762912459696393285331163664251645492183054850598084597545857095449973071397652339220728679433154323795032069231641953920516007549028926467772799802818148956639106318197896366383315416103680849100782865709303523653098023874969929944987179697563860409067044013813431230109169309902190038191281501722651934127480212224157624467269775325071310423526365820795112488875271864265768634505516119150512756934421169611724540814755548033906721963751966107854855847380598872577939998413147116400117124661436632718259936620352502784626224554609546603733162060540816247481830605)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [295010370147117773816502785,307088411101245885639858690,2505890487653160660916374346256,2505890487653160537771072035346,231612120087265963422684001689660988623964026330807711020273879537025083710011,3723878398533530359980925164092,30505942506474107692912768907483709,18986593655225557055714709190711873,2505880816246603589943026129474,13203337079074303982707580187319912801902926403,20528116214689959885328218644421188,2436495720228649482054496197190,284124281611710407660214856,15543189159936048989874729290100945018277143215384458021633170949068582974000688405068,43401632309915358124653450178296273117853702608071812763426279430507600461,44285055842304550289445098928667732375767444556509622242487082531153910350,45058051433145093433637791585242982472279487921449560339695105036793092687,43732916134561305186450318459685793585408874998792846121103900385823627856,44285055842304550289445098928667955621604963716566477045516902323727571537,42959920543720762042257625803110766734734350793909762826925697672758106707,43401632309915358124653450178296496363691221768128667566456099223081261652,45168479374693742454236747679039191633681186504947431721547885631800220245,43843344076109954207049274553482002746810573582290717502956680980830755414,15543189159936048989874729290199036705514151523037686400942072634356860486111878847063,1897361958000005980209317540325466204093184377087852023441233782314707421118798424,11748971783332465875732978224517543974218413488613748048134794342007507557381002518294472863980121,15543189159936048989874729290199072627763341564994515597496761029248617351190946191962,127329805598196113325053782349127452497172299081903781111794170796293878945949293220141659,1862070986719092312114951920221,35420342837857370806881,302264220284781502168406626,295009779797226828402891366,2337458098053444064111866976871,127329805598196113325053782349529236012175028261728325869060927827747897406180243536026220,170161711596501843242270540638076771230,231612120087265963422684001687834022347089702316935250592612423219402985380768,3723877189607782855722345995169,10526975423375566454107325170095629690357291940,290168910709783553533025190,299840317266700586930936744,24015492194255641885658020816919465,2436495720228595412470688488364,212686864880023668691468349528762784686,9817805463238320359483404221979570,1897366487754882772358627341826736311067358841379847111944097385692152226651249659,231612341010568682281546991666956803700688771336964858658526077549590988397566,127329805598196113325053782344506941589726357220429480113218936414769831849140818546990079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8297859001427944720402772578335723756469560903540834271319955952475621493047565604212235277122907769460690507655426341405403061377890080165799947571758803434473758459928004324266913917536780728001274232102791625381034150533394440193130214016354331072256409387877921960839082561926465654870302758579013480534341987632820228281655655387189169594242933319478307181005980511794482194656386564143437774879846707490460404448442001609833216775200338838691443174404912411838239656263262954114172581575004592231365502626602467766288894043606434068421375161215178625676256687160566873952146908685858431356210920266158072302988112977573207506528249987155784888393818170349863178147299285624842603336580237943625693578709709780523104308184313728286001445371566525864973030458800284227277389549222761081449690698541630693498147399688916074083885691325932713401197695135272424488032652141644790821811967919063219724382503627431878758270387316380441532052964680307364794126760125535161712689405968417249656599841663228130343651047308544953594662277353712542414237728487766926487624665931452118069075339148984483847812211848863337890948871637885540588937563109239819417748655991875533328799398444954053667045693586622743409130618182939286991485809718955435656840239682814275555375009653147395503139716385521899411026892577122869021268634655877449379630015477405472928908595208144661466625602681144195271423877398747910160825903390882781899606579165711478425694054100958278694609790132271852605847240350433429642551596192541646558171724432553846124630022129612287576443653053285677781102745985233237410176798541486618515182768922010119573008569079380285605780888573951813720853551850501771664374777320607045840137900540527248740967934457917319690630309397993727049472494577514143744793794524051970944410610414755348505926196069060211183179582240507830988570993342327204449238364814139257526091780267082543951290265925452269177954940660050518907701073430656624551854996694214254773495114636639106047187074959722123689444656422822786227682751177162006466294701222062407901395857039150149907598320337917590779151152209505159758101558653905113987815635415619034713719113166097381614444408423723601721340234267465371301092727225923154960567960203108548332798099374981355529760251381700387068983543760721199392573196967898068250408459033953110928348415239700898785181819218935553131372575030422208842627275904762712713397603371052530536709313681003562734668206123957888110084244309039259575588047486293673153951354683695536616146562290483192277105418690568689734552038290400967347150007141010667232920769146928375569732486614918352893532386986241665960587474297371039783931052689114359243625870038730285269272178188634325290770884109087437423152782432449067845248545972661502529371347770716627413550208081878935524396009556580176272843136103219644537616566465662444221149916845038682298355395222253761631888266921266664584985996172880086506271155490990444335972156814944644522143356642053980385377705423550603222783970318885841236365123791823138092724739716942793818)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15543189159936048989874729290100945018276830972282577201877918737764484440797621722112,28272963877840083425620605674784426556041223427285305795792134152309906456,308312981921908126154988569,2109703727635435256167126375451,253900693147267739824004124,2228553225847157128277437029406,31732093114755835894816,1377629194917999085704025081057415922457633,2535609513881012426525422099490,950852806093569372071737760806,309522645737393088470424615,2535607091896906265157354626088,2535592584787124941610959248427,211585485429524904333024300,309522350427382523064327214,11374665113670900190182015269214943805320666160,25475914804108372118465889325882418,102809329023408596227122064296600597825996130395948997796543546571845598810582433996430715569853111348,19148862829525880325101316892433461,308310915688428876219194423,302264663042668083249224760,257528946742000473761553465,2416735828444918131146063748154,1023691663360012795665356945191217847049281,1862080660191720613992047615042,227305210955793597484276803,2337507670653596743769121791044,29856974723800044570495393638947910,696981374102545643634264981916586035649607,696981374102753636903678039636835883818056,1388507595293732630489685157750648180710478,297428959638095574791593041,2337507670653596706383847398482,37635645818847963880531,127329805598196113325053782348324228686301963899364896766096478157597193102831720121703508,25962752060549764262578406019603545,2228560484125450226187356773467,37193103907133142899815,282912551400559433144736873,270820635972375050818722922,33059303885337755950188,2218600135884830977534570044525,1128509459002616310584573051652843380636621525213256821,102317246523476110492938757676778194543122105965688,22717170333583424789534391629159688,257527913670236370182446345,162181069650534072436592214287120604428,89162127103060928334372557781769050996513261690131,5351970712415765894415194647641846038429025095495948217061824830512405,5709671416650406949516481134643069220587445554,736385646614257417030006212522837657974158294275628350,10705642726473823575587132072875593727621504434,2278081712621916259049852313031,696967412583883564673603673563082477542856,1897368297006331097720519250181750998873532301403997438983883418819789998280089064,24096770406034376672878052190068206,909319564822233763094545066502397210271216,23909610736206263492083,102283648500,2416744297419774144190507032053,76735950926670308411697885165700934310487121417098577856896502,473913090099949039000690167,1897361958000005980209317540307501790851840519902605727752897562965818740482973176,227305063381841007807864313,24015492136224988880823779756383739,85080734143402544896157597950016790012,3525793483219698919139366247934,2268180609716532538757097922047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2322569917020003577241901411572200374935012895214869843530208474501224949305559399524157303975491761712750353800984804659713609539348580005418194253355940597944859269723682240863299279185488288629264011320486700869869393519403684748071203969498110986010619175276539381360647608789174997976318016427500888547427057683687067317943354405675071505270729964756570278004797322350866247889245767937863394980896310296046838922955466722092736030782023760337051853907048183705639513063624668938078323348217156482433934528592310642586331018451021786961854135184769899369227932823365698998001815295625191112527894638973025967799548559758304161569754817612853151440612558688626018640587140392172118602772337706864678864475135129097767358855117941785324637929059918476999443661029684708884875362207527719177216745114971474291809494306932993887175789434300471202202041524508355163636116961808271973838119168844573769249068432523524237054037530929061651487053191127613035023296454091340502374826914742796637830611365916948672353833158406065427715203834378783472038835332241427475076371409208720024084093344038208271467364383603551396761476578638551007612200399934701177984938144183960873305060821648417728121042202214667726767594900935310851762276209669263854429419856707427543475225300998285786886598532401290262651370875896358562059511160432058721069527180741514419814307414689219202399326949908982131070662281374370882705957610899490740695702235007458921610841304076467939451068477724302625527925343173755680777677263744713181139790687124111141514132715557706131733048511197912478802271771045852118681652866121844757820542556127731003646181610904165907331008832657639991686442699477918338947390544250437961658384772162176808226358708537196005292148335845926519459181963896301997253131484580966130479546671542453200859686191497296940854539643267341232899141830121204213785128599382490981426026392420111152446487067678443204510874665913930473107563100691007116338515053212936887692895710098220824621782827921483453458936990572337155000070647048081239878349574863372452410452656106526491448458930257989146710982970498041671664732568736319273549382402196903504910032081909511797535549791384029197547090388499297961888148312626174934299054374331234407321983488006128604853881821491914498026079328691627515315610363564875925667666718099167115185108431174469450797717915205500160386581728777340753375235995583910360203216946625223083548409421387638444984035256738627334116820466483717380505266965320593712446603592846527121145004276686057296620834155938152346928944738353557987990589508242554496899339059760512422423409848317216146033276469801585477820766806799353552811340787191187796935124721865666522057493351485752281027982375454350021118209873356649287418043064587528737040109260986321150180527634970232930812891640063985631204155367337161234682765768556470856686816561145436903220375752085048545689119155430297062234919780316513018845931087930661955928077448462007561532589044184539661958214956144124363658780112294242333444403446394564097307532816085275269041958224172153514477434918215093824)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [19148892559435687901028250472881666,164844068971183393200086307922794782249,20122260003954167528436735651094069,30506011848044368562140501685607990,3424327943697540915531035351860162276633969289349262703306427822546509,31436548934595548847726,51026462669633938023691797981027883349266504541024973967629944,127329805598196113325053782349730495691339090733315354601775596021810504166629552535051914,231611567839718433508978447728696979836976313897638078316920696516344080703128,30992789678531565876379096182627993,270825949499359412725259930,199496669847150021969125019,307089590593983898610048668,24015472387221949565587707439226526,33059159596418252709535,1897367392379932885359842588493420131787487301423746710335494011729958218440679074,31436548886215157980836,2337507670653596726175056699045,304670559425987830271483558,1862084288445315304944275398320,252573441568105699873661650736127024818,84416120135548530826572844014368661171,19554580365589978441675992270577332,272039745962226158515560119,3783299521305122723869572931257,1285031179773583996347297336883125703351994,164841553952394958687476948480529538749,104453772075310622195943612456230751323279351844109785963574993065981258073504834351886680154807672517,22716853391916786698027702912458438,12549966921802807156631111364331127665109759891975377415904562804316021255423268862664292081802956,151549273994545798777558998181557706447,703349849344739359238022529322507889552397521478078114724839367003233956620184091902665255645437094993616,257528946742000471879360209,3486222926243858164775181655765,170161873954822338079237654625617682139,152879475506346173650595855182059478769,297423793973223808626892530,20122586822542685313593388487679732,282920816586781352431656700,3343402017515050989596057187803814095112376108840393546294199608712963,299839431570735084245360388,1043085767460422560358840585008992220703452827732434055899371873528521866565205840575215902498,15543189159936048989874729290738585899821710999772717395148481871418653815303123705646,1285058431381406549021438484378456609202077,5787373697807465124839027516589013541356119285105358020546,15543233678381710859398382292787664416289995517081394234408437160502133119269058060285,9342523878262999853036586532331897982041877544857441411071]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1401448256572695009908023067399546407535342283272374049239231685993240251332793875645160292412946629013145745059756964547416669103295399601435105216747383176237767305803047398907976106056942937301949821342036052047147563499696523017295899321948681190508450032733443040859119797442034446433637456402084019426839017308811583870383831366852774080207148736905290187907243092800369590729476443607041818548091210519764712934671642322221860916160607637721484731306493789426032062946211788772963007545731561292332422104692978441321112497443393639166348048902645935902077253208734115054837053921678768384944103253114806989970523081279007925166463702509717807020148739308963048511131969640966667966008847900396685511015855476522934245864141258272505039834028315140825198873386307881408143139896226437504269121319299193822406120535481096514497444461152804616207968790706733356396752061408263782859123662935006242922865650426852884092604348133182272604860417437145022929645710760706186267961468876685232680161272535287429396099022293980646116296457628579095121402937827178023870391289534787078353791428557471528459943391422892185409694597567061895626921194454792379437976593215969644735833394687343451479304383993699829701199447062082216420528410934647934942004111468226111537603424200502208158803209156994932303731664454531356443651825656812126348900497414858537564575703603617477442849697658493675610253873465717377964795795341805325142215629479748340938417224777803126873690732691907796208572164947389398343356118306983436919325850732963340515046008655861129774982499329546062797881835752225644532482711892118600517192291823643483809846494653885076514955795563431978001895194629639220508520006612437903449776339109336868997166138485445008913355974184544955863361073038577226569564069651176919364954325275097618204287939754262555280966448594524741343912916269878225645201678794654845890926364468854194830616301311124138611474677708962075976155418503508788575787452862588644260069682877821494268288936382799755116948491245209194949275160727269176060276057251342656105825058134493850667038782255021749624937254227298188710900430815937903489897030295723705319042277776144476943582970570639724930565280807594267163355848326595472705754170501958468491338123357707839345002051704432438309543379065029280393089334061417641850710081543506651095782751906492722349077273176161742448663296501126214859910191685666772545396634405390394172006226023011077096732700376933694172635284673383389653724848080342845797070839335399029034575619523197013190581860717532083933141784815037484710318548820493793234129322517943045998980163805552914174485169542814470226654159388832119116332703903591933521822183559952142344818789972944905137400024823373146560800594538556084338182765722297087140606511698247671781758597532744885327251020972428501186416797645412210693563851733851095610799307944807020819702128633910274330693407131925884391770401896125140369255737577808957615980078622070709514092772617692617943800328613990568161939376701232456357854307472554220853527621)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [9817716331555491848132410383048928,28272896458218522603828538739595937772781002853965737646879228032908730622,2228552017807249618943146270975,37783526016212301488385,2337507665930563710560560652547,140910500516138316243015288225541136644,2179001773910124906287098077446,2387033736033464457321937740041,37635303532075701674252,2248670961509706490331322045985120718823698,309522645521220304209158419,31436512846421143691540,20771683421107681580627747781255446,28272963877833856540699102087466701452933401422200532259191225830073114906,28272963877841087761898267543706640282348936653911882172663248397831971099,28272963877838677354831879058293327339210424910008098868172574208579019036,28272963877839882558365073300999983810779680781959990520417911303205495069,231612120087236344340652219979075232901803670981559678647339727806517860049182,305885979562621032960139551,282921849910683259711136032,309522645737428272843039009,33208012896797813874978,34831578539479455080739,1238086334215693915647080964388,308307963849053923833487653,308310325320560923475386662,305890997725591199973974311,305890112173789270858408232,259946208121448173377921321,2535609513881066546688106078506,285340291827831633759871275,425564321925098646422987052,2278068413846974051880997658925,1257898213499882300444222693678,24015571433298488598595866087039279,10304662518261697237137446837461296,3723869934872273547237672100145,3169263123504034425896656478514,3723877190198438989235613901107,231612230515128526044829078986863196336751455383436948123103378108622119936308,10385802025136883935279261779665205,10385792179652536075982462998847798,10142413177600879592782470374498615,10142413177599551355144972179087672,10304702164991035048625535794323769,10142403264405468647333385704087867,10142413171556249846133802480869692,1897361958000005980209317540295525514926370968296213037338613127168516167089561917,84416120105873029470470410794578518334,85080895838114635157125884663571358015,1897361958000005980209317540364380876502813680255732803651081630416742598129688898,12489898257260267394153936120323303738756768067,12750704599036941186028273004910980385941509146237307258748732779508600613797422017340463448531268,37635591797640520966469,116070899181343917489234246,754365772826754788701465309193882856047131418432414024,4215848693054021962,15543189159936048989874729290714059983395202313530762584330761957615256347893209964875,1350399953906370825768202070433210062643533,309519988901836724865343852,308311063262366074879844718,1393966071600163884880405299998037542445463,1897361958441785159439238689587990409744649121939944843289358625800164453959803313,16771543457025398671913593549784683017594511798,70000501402094903511096163218638964830062081192164475225324871553993248556266896410191784254582333931,418006370311208504910622834346985008857697276141168607291836768759,217136341276647755032506051511778950773989791074979343593743832485357209559551]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3378603779233533815570106078630861718953088213533691945711755555718069561978491672944549135364437540462611724150640113368953962659645964523321610892948161716913456169736183192991822550185720056176958578509791813324090912027627520119223624060990218253344939977708108807202490268757390236137993315751009335347407993947474069740034686364021878626141304288479447867510342268567804737421237985187765061234822390998738085260181316173021060518532674594042260342525563286552921833179624372981094648627199577569079772088686708460748496524793567793940270626047695157902684169500720090952494040762388516899005348821770848999189876016959333928957703697535232933154484291233933003908820237167660252919301125194310590622739086450026663314600990474915871496671354282789237605583288357130569904649788367091910532730418071318753280506156592923209225382175064645396848223644426004264599914670909028127454271760779950403732728934869870267816899218337172712063829115980605239540338728063191170532089740988937541236378422963864967932816719585572193060107586339029795267688609781330134000800717169754363458296374409332104989141966080191715438374933945942340998164961784091671528367529208780128743240959906355840271710789269576517963750417446600041255177232180805527581680405638202717806206069139397795625466086433153367402071259379998543857039603767895073893690916562123555070606652859464025147271078380757180697078366220025902131131150499204121788617810807825337411229264058376661152351061332497816910771964244200126644802860332587273542499101791411791467971098456616603857382018691943823162308027957192642948695424635716720655352219242119092813460112396615814535265768635272865678774473391152897430606793857633780651194700140422070825607017670235681044799111756248794727206203035916502342569601388196916622288866129514626380968665586391182960318243435016418597411360763620824317190283841289347721828771255513312667295421330344409086176648955966125499320356336153795002625688676213711124938745942469817646935952216721854347050933309571866630275397940165389812850886513485533084536399094031176185836907514633084270478078829699128562359528829601007980179761959110649415844881153117372301174522842855916926636628149303209615702594637539131174618225059744908500489271156995422142156394767930467797585572283919566883707155013608544388048240433787468654880500609123757478335578400290911187985098913492444713833506394981096918085691382596958068375995010266407608734150818946121675600495379335821997875435081866477017223293202823772743662717283027150891904376403265466130528004877418215009821118740420322811841012141643799096381328362033980817962108528160863427985963755768770202413254656875420175188578371771867697618571790332800646204239627944492200300893639486813456064017673111559833913668947977450018417841447384675158259667836700174824287306480095011731073727396144592278920349991539854140238536780670129511447825712976263963760586131001974548161603518652118912302696810230160222753161557248505382002182854072202324932106123391957299448769467832331922316171465619507137356439538099937124884810226600432)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [170160738021022946263566011749963899485,155537526186500447727408819318322340446,1043085767460422560358840584984305433567235358001074090528961662729362133672982768627027747423,15543233678382262999106125538013264828166233766140155044930697984180220423296460464750,298637885547795384210629236,10884005153190320713434165346983912170620527223,76734430544409790058003468433990717315016251138179983305024123,4468072241212072573,18175218016317213327553280978231979,29856974733472189105285962174604022,231611567192600727470487585968689452495860125170509753752317348107090654077731,2476177510334555939558418129700,309519988901836724861182757,308312391463996776758846246,35420342837857370809128,11330128958813621388610467386542055672962655026,264781763735840319162917685,231611567192600727470487585968689229477515781052818845274624374668008310645696,231611567192600727470487585968689229477509798066464707609018904843238184526840,229802316458866984985640822964162943119854869121360461588521926532941202367487]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13262272777722208896613888823255324050178587742220123528643018482137015888549172070721271476375662776291317791013472830261439723892374389581230258705445716869618820754756524700522917385008497839663349821057462732633614764292496318466789758534164852316652099486834728234878095978446762069296076810207435966708458794767416279500169114653383907203324639640035206350517486808544647385310617930124938588585365930217229025297411574444765200535259397951057102461706752991838168478346357299123074209097769189174731060981331008807321693995753941469285302709947263866972077183399225252430091161235829419994330782879231957520350892232296793317777916043609757143890453889841047379467366840300455565940001201060801653298599606094036889345213884569708469065102297207467143932903418482706681819785559289942967785071435453540098391005552627602439825054584378604625799594767500265925192823666063940975648028051636250237340074885098107244678932558843142286235493379832759704340247005493238310996593988427144442900503062809538930173428204388415713553664905063519541849807532142890032904729750593992812852782347463632292138417690576135075108416210675991602670168237245606345586378017717548191011832032518933121226973185755477320374694903519200765492377579995437059784223093793104799084034986378925365427896343257228916219601357164838593138122358368760585051542525456346388528655167226546446521318819945265766339412460759354961905294033490172032595403919889537466161402824178031485079612250563573944407831820435561341364806685179581713108050543431688477908501646555402786693021633207030404292717893641225820266841819314737264125736425763266825827812048149968873095741592694415287135817751242208265021406012509761059225404513283920927403050613922414831086333158702761916221518183512437026849878919425442283628552093218589792782521754075108696456021182855340685814720220860230623667811837789052463105862418892375305853862952477889455864051116746695157458873217922174056468854894669480724468987480604662735134021677617308773336876438251614301363038363047226003056170832876596269024551217086756651002953009181213822721276339682163936635146771886834034015496722704276981781778559332801783752886751325860257864512939179232014266962540500453465122090491059866138324106883859670717403294494929457545735654790024805438870995580409022175947537666404848958910190761570773573950812418172660867376938559296097741641076787367275180892194665539730952654659851758606602501819799705339553719486329874707591105230829652789682630254008222445693497000560577457399229411394585640440775566345079228770225829874967545642786318846115087242611299180023061766132220156053683750674252253747092829335534692172847569020564913553192063538827862870145118465319707246664267814476640379648664290667021319984804700097998431663225004815302422242157135682466556712853816533864724510165465073795929473149885199390229431289)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [291386101481408729969042460,19797979183146072394007623774643229,127329805598196113325053782346716971871000409912240489566523571137996640890205054697677854,309522350427358332196889640,84415795448678549124482317057082795221,3109852884902137712962876286166,291384920349360462299768113,3451281297096620909429901629219788752161112326354866826411586851120498,170161873895392750613622993849706620275,20771683421097941411460480946447734,20446778557612594255219891671803256,249913362983719222503246424401524434299,1709766039860482061696417324677295856559485,3723878398533872721526152504703,303474179122051077823407488,295011107998866309462500737,2436553755900015493231129634179,307100955878227854523049349,276871759909884330202277255,167502200929530090801243688399400019338,70455412472758985807693058785398695307,24502408619624691962260516243973518,24339485793635942417332289520444815,15543189159936048989874729289806681928457003463298911264430542697783463227649146627473,2525695110135119783458046682514,3783299521305122776650426033556,24339961177118580614634365438305685,33507798548936882687172607150040476,20528145936132415702536827461838238,20121408169417104126361673997264288,1328603938170560886248023608190098169079211,222469359995293901565765036,2297888753102746234881818404269,252573441607618231214372233678394140078,127329805598196113325053782349730495691339090019762288975119473554418606225128192620832175,696981372398872730349841765408486441133489,2228553225847589487036609439154,168832483719567635392928339428204651956,25475964284228668315058909844972981,37192959791947214529975,304675872952972190299071928,276876482852898320895092153,2416744297419774144186211935674,842214023359763220292583950717752097444488423069497257476793130254413789626848134788236221446851718751676,102809329023408596227122064296600597832579153035065283484718787396586646844294799825825100482096604606,19798008898543603658979932391253440,3723878398533872699523302991297,309522350157098365767034306,309522350373271147880818116,10304702164991035066639934303806917,20528274684314352480884928457844167,29856974723799011120373950611498440,168167626293144642125350187736642233802,2317695794469326133646864033227,170160981320802880477821166983538058703,276877220794718876200478160,297423793991242609478182353,1393966072005287125094492336202654871332317,3451292826878363518943829188721106574132954358128331206324651008763362,11419293828650995014308597899972223746239145447,523865037768472817279526557381009635263098812877284843,231612340997088699707979822599306277811389520822084301001617862653262378771967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 427099693138301177401880048709484905813858992907616860914650963929317881020946322150775314508380057376065749440052446164911604935602878302624673581241201730007788287573114839636784230679511933317780847682416221005502324491817222625252215708045935101551310885120871935912948162965848520185557421378671471886963408995090558165166257702477646776647822934084832383638399924792904177253277223110348624318636836392232591244532356235163839133848045532947489395555845977691333445551083502760953362151942776486855343759860232177041717378484884983630799042451277265347263491173669514884524553784368189540066664874751335863027190989677442534555001176687941634475906330224971978457842276871777057964441716642828231672698612965373776737712821398144189984079671702850139368984924120938850599205527334307427462386033763417993731709177572705710690345239454291308655927712910678462164439605706633281910088514688967648843789560462693437777421468074494182390840377908810000847212558991535067942364600784097456491886201197003963349738152788858258492436905400118480544803707888048099972788694510001063415784680131478541739658961883770902978237126801124546082649548150897923545283507039025616801607863878355260722256339181986562029439650574801023403129737693955425437025047845871854537931069275717352036336837549844487348321786362961442836554183558307669553518978337539536377701751024989004909273909532698283911205062700420212279601049732047018780170296213496261808172391114338499844190299665907068082868147887643310582268176248904883889501883475695329138897534629863393511689660191211811498671181183634036821147004204606699805322280056228880515871236985639042592994168969148990747029194194073713341511169658225518468237645691054693296742660604175570286784729813090776207301943704674491640065640862607972831682367720814553594057472637435910884863012929919688201641260774853526081756107236927990117150082082369172946558141540289495394952711861217996469112703622377544535221422037431944443734699231809965445478997974757475247278692589902315461134766700428658110676287257883304156723392919503732605411623227934392402959817248371970337411842151559291782632330019561348296825695518017619100874734357555146320651571041798125078830369088205824914882879893599094380128172637163179273651331981283434183728784877329696043499536149363848482666798259175100577716384198353925503350546933901301504047031762499886195795720515260799320455699015385571625422879574802225618148608652759636343138220487404254066715824677535994860499477096343442835556059183891633891468349230148813732774855610383566845292289347575922286185336304808420825667754300697423316568455951798477968347379099319664143318352606232794061338183366452186240604846438653217699805406003128924448632289045225155149101134665785764342819236754531105074664329798442385211723437970834592632459560695533203859354024584301590532556148483969860748757606490998336592830285264315418000848692796500541691104403827358468595026695371226810014868357457097198580318268766032440085147671439304091188085993163596837018897467359134900980877362054739954010553)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [170161873905285388529350077138212464166,2436495720228595432262971631235,28272990837777108800860307969503838844864799912840066980746439691598767832,207956492793932798521288409,1388505601451738973671156834612279234766558,30506011840789042324550737940227807,425574947808184233476794091,309522645683385077314594672,31731822944967077963675,1897368297005683980015083557269965144165583196606720367519629012184406897862846376,2535609513880724191750686418862,15543241089073103060862368374696076868499415456176090803760919655977417399849672714207,309522645467177119419148256,379619974628471217819822049,166173459780912400963429974795583334370,21156363475812148520484798086482683120527505476884077608760194891772165119316097867707531722494239977559726604478272219588597,6204278352976510228343525154636265011297935026832311658495]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 15290488016176066450290404116002869486188013710747855605524811224729898635859176678218857564050711313004770201034571676521482133333228442408643339116938020819973641450646007631686677636300621852226738631601978473727521737077470363702163281063489505584466957997210093846422025105552788677911353817769526755585032581641274979825228011249797603715537871408073333611418862947848306959281928965955224224891579477347160383126528290303033342220135414982009720531783969322193744956303936010530191318781068843322320744039829503997621989462913431081991234381972799391340725887181901392471706387628160426650741525826327902482883334558133276216076015528474135563209641323272488825345823612720617687997189574332095019363448906923004119989153265255804823376649041231819577498565144995361063066920667042970907755490217444506230377992177508036157852972528032418580806430056646082218839096757069556423597012370677647770655843135024374444245989405853886650352554267499240074855079727007048181309743734591670040031721118821280234805492581959195267956029085381289869575305076594935807062007746464308456465063333854960256578481605964639484998153210050403752803560936189115695305672161589412759475071467842520022600078116965019258983134200044880135682446141079299444438351371773530233178812941901033157038168465577329885478717554300529426334146661828916935771763011205888483719659547757514680135100395401671377160577070027627219576043134482119191468358349499519756547780758187166854620735359740205874014594475045474691366008425310827088645965828704469573218014155879497375365256420917070648893543190653845617386517111130899095120031560639380736440411042368887517260052933147716981472117327975815562223375847096107548768401970799788288187145805855404690378444301822604016673310687005771945614437811347965655733388920386992409712445861696626980812186980678582607905077560665343325941164694773366506553400109820313976852028628670416779946194385697851801704622502140509636525783881987391664415244104869429368231451469715324611531825084612664461136751337065664228095054476578830917185633438567040970439618354824623997582052468941131124316081435890558303958561493309271804698193222341869379225764559406445068853165549332862145570929689303760731417698469045078545809147625263193981886628930703139623575887858547678692542514236989869167679255613135746611477098636455224702216565796025719940409871270747478751412752379269217421451878194719928016655891689613667502831990875062497124502023247336746446559694009372762939153827751256209482001960860579356184532925234444254212667774403488330531674537773553078166401325109894149345162996388843615492551937215324430888131684097401075800231281644025156060620216171402537365576519225473567312932992403079860584334123965159184942204823151839470345416407112819006796256892673451063539170726007908794251564828821160780192704254697136231423597255983810229450750346307391100788)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [231612340943076657716685004549556292012400292553937076390381269248734170916906,1897368297006344505290848785306597867057876306001583871959379271816505970075314326,231612340943076657716685004549556292012400293366005942374959875118891577321625,159525858289834770615742976080982878363,1897368297006344559593302694977364258096300573206869646132475260960995328056567999,11240925972041542411127310253633458757111687366,152214456206952561939174475619861997771,24014927625896258540359340074903757,7211422693506478556933469900048726070015352627231434612865327361141444059076128345117420171806625815586875600,1897368297006344505290848785306597867057876306666522388405495634995192656236062958,118124089105204446723271751375715884856736259052681292000151581539434822657369491969317200690782873842,10385831803403870842890248682514734,127330231001710383966030962770771379877133346477597044474464758892578598176373678038526400,308310325320554328553400771,15543189196125604597421977853881915740063738584118169762376498493526117019778957650385,4697656368269738560051187909171169761286737852678277586395722326229597756098364905523612501130360249023146495]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 321384287747629181375077307171543408958251131032454782135054227821576972959598506114794822810197796888667432901237341612776384762144623902925313998875440650660514313116049955309511217174688198548521481673395570591275288179257851153496100875028867177867594871644927999329925673460112841906258986323040739522022127312210119136380518592401088222391260882358257981394199282329177434306144341420235292609945019380792298354376802617435089041590962495943381387918667014479863388839340716233834607813983781627731794256353221050355607379837197655327833522954894821948617219009608258559491437237455225854335586117951918113316817592884906191497665287906047497769368589186925462159735330438488185436547429655115291627318751058202070046149190350712547585566358859720226890631818752495557653692743071807432968608761350434798273492918073931650024395103168622966592611537957129122149957727300527603002399649402796274066404308659864876511785251914237997776027251801643323464842852332558077782785097275450120527447019749823127356123736806797858743612503365823193352250429377130453590823317036356084323833223377768491123380006534275224286088548087121404971857360297582124761913985386691125164871313451957338596564528637618897136472862017847052942343202942714240016039100225607265587220780758580300886512092953762515884110982421364280657130662714596037301268040706616450314439363000797967377066177398185479715001292061400004117867233105605786693247107564628854683097920140345664024675375152437790451406578396997035537836760713846846183762519975500144385717259111847761926510395663257878056135738562072601430877588890326985350474843726879654922308957078927071225091543768617879846541412198831297914273845321542841539182428666615215995797845159251751867838495514162129027112083460822314909985400382924274807972936187174998235380365162202007315745519421761363511923298318418919129892783838063566533514317225658942567014865273870883369869783419129711590162958013098548728292617772369498502836150158854896082140360365883111102322719090440387757118264247119407192950745797339741574728012036254824686327366639796459564283109551150377975557336062383122382443311715392448401745747826402005104769449297802391653372972873251094690591157923403215019149391277398623911612764250430809004931773586739544082652584251176500507676643435535849945940200492172131471323455728621235888974644378960605443813839362626311295623116240414224644636952091702075201335950735887413665347845179644957913963004295938848801917750366567780363137502278192823006471622351153542237335276945980932678294762515667533397622611395848898669880108714864473970777922258545113064357549714016496897146521453987009627423969266733905857646578044317755555653497912737655486948233984489801676272445069966807212781761730370954018984639862977097118914363120501426290558360275514128280466210218986712634824)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37189807122657830152719,231612340943157288243511814612621809943588416259859839244799156886063136320086,37783526051396674103896,2495970041049237440601647884899,5709649629272704921242667169936237985821764246,19797969280834093634738913020619435,1897368297005683980015083557269965144165594094948518725851286411180128821188701172,748379462388150391262309753574539678290332913982712827,309522645683378480244829180,92085487222343594023662363611073699661486298934271]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 36413049046074585919146606189418639668890250699816422243215423109758916083917379580353684360761896250534151678766186415160350089908443498834833431893928368711130224564394260479821349694792567314288883340648512852440196924608300531861871866170393444160982437400539226417918138312261902202347001491324814063034860033731342750587658441926830147258572592405185878928237861094325396961973893427216687520331176505758226673608443854059747449081734587785291126567099499735208575231544825009757796697407538381661316571295114390000321504097785196514883539507958322811654787509966031759148221316994390073812859703054130390365000080071882621050343445807386756246890662673512462609375625678292735065076957879509898048191821192602998511509585330882142318173221970323276571415883679569366378390139443527037789365582317502003293392203611088743406729263992015705615993708307912706211435908834447821425227494973800547410781841659977407663528964836921037662333690852820603000862454828540976129733291738245405911271900000354538556023462987078038605239712460170620463092457234765585222869590045227848288573547168534486581473695991528495906257429884738577001732583038391998778488734757048223750358789337224215146227363312787357840015025741912361390710597932431416426862430384807755349261196871244763415447450431704536295159777058291197695547556363446367634213367075656776342740608213613729603608199641987723629736435288465483738789537748028106239401711980888107521475943534689923744373592420350743845745223630223693692794025178950311780584020182798566848558506742945716093853429221476781842963749029773290339923479180301111256153930652383771102397038911473635461408898228952886803218729687288860655651685987120466403149789289371956049182358732534148108841240381485831937960611072131501517579639737727515451117894437513894115280608057636314637261865075406926265756288950287300416659558807165024476861590324320355170060006024367363495399018870126908436066929962146419295400531085863973325519003040511218761423045406102934617281334196660203463735405273121384680376871478796797261102004590960585885898550143766912304831452279180637943296050468307630088611860922643235078725112299620676794410513374043657350513791586623847191340934103635361242124608071037807893745123742569781603515139571234520596175059555528612976110528951629327240584350174582811598408112121214618763596988243602135377824978136575278456280894857683222051883042483030531514947735721407183663956043546880071775706582665224503512949436795559100143626343397420695617243935180770965286666064766198253806394552004577668978268381960127468810920761585330835211286755442751608145448151634970659946891456830355763912708903610194408859256713110951152434588838495995363106425456453749748461090307650528107418000557713760193425666460477273887172809241943785277108845305964288)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1065671462589152694146249770620076824240786870096932054,29856974723799454148540266781781209,197400175209253154515704488907918060770,231612340943076657716685004549556292012400292554521391342921680359216859000052,85080734143412216007620714575462935883,231612340943076657716685004549556292012401622918520280949259505709107878243715,1742394604990721202857968245368276875423190,28272990837777912318931274969428258302294957587150522020310213530533965292,25385314061759374732781,299846662568260596524953072,270824769051853881242332658,15543189159936048989874729290664978217527776015279058048311473007518406824698707914229,2436557382529864254574740090358,19554511022811824590417138800602616,231611567192600727470487570999258619836512674334230967775734948276674862460413,696982703249649497591336151901919766654462,3723878399419406447471489756671]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 566654993399404263588476855622060462087657751857181274145107598451450690995605307002407468840914796345281383658198851556775731892291724458314878133719478769404991884360051085429374627435083456139158050272784230999693549373315759545742052908343686784717539028486508614483645453460541863690718910029417410036672183206345647424987840610726321957326617930367906775408823783490220492353522452644454764580333452998666485358517236583616074999183514897815603069898679943043993036958901768964386352902361485752341121678562202710018092238083005874424756346049423490784157270459517196524112340454567465579101731801746214964404322943906487962508656914569013875401466955581938806648222718285827273972141987706518360255769329710942365025629423171927887278376941783164625234633620121290289546825437063285932690431071545008083852984173190725496009341144797074848798651654500851734656462723590289174792244885949141138457598469857590866893921976993157907507808617574427410852011786308057607093975454681506304975301887635234294379933380825563351746377122972757811702448990752092271620582152047736722665920470861367113679033244521759534592343726175760785352036286028609320552833148040653417513275761268830970379935270848217111817256842340052403131679309856462804021570241007800457116044094458599938548186371823566005799995643919083029974808255519573029994180107637832226148087381310190956123603701246656589554059730800672523157470473928909786148110743734802557798386438833389166346584309621673724464946573678216436864324277384070666574664781593144780907980846222773931224061432316042876126710293618076590413226777536596337992528996212713430358149507995887734328532107495061304899348538134302728508343690421276526179962930924706050428719155783382631575375698706492298527495036823099042833072969218558065229673518796945449970797320765995457059016173424787020772753674488466693584681373879019523167337890115834837400393059670243183701945715338104468628721940202845538203581432864759286975502525993743773989383712720545939672916493390760179081812419494749322251339685513080334191403855661139430072292424873590903852971843631909414782301555941312297177866764944399136752713390037001776059029797591131839135559928733610419362881303520109300310703129433957569731788660234303568592101860123663819003950878617051561333310272199799268513684729598940582436558661715525010377381263858542992911093625398766999983822508211523557972110451100436524899896280946827559348432159639079516870094827357183632989458772189596582441823728126060116065915814939292847209439404668116772127672083286680970548057803462538960750213488299884889082916103713166754486032954333987851483545570090307430305291393244543633958198233551103517553731510905359281112190100463520723178613343922585926647871576922904886768294078389556292857114024647116712262907076844901295446576755695894643311389900280938153000805051954322084695054408528111634709932947970837649688272)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [253901431413351854534929942,309518217960358054099693148,2505867516734332337680407637603,2535607091896960275367265742437,766335836433808616182557345210467535183934344572710522,84415795537810231953065727845861961339,159656302076701448180867576384420228258146246072210795312179844721565821906040927510539909,3723869934872201469844639756074,170161874024143353354186217314710957873,305893211515041618642251571,1611746120192013065076491837621997260287797,25962682755250377431154673724075981,46773449806549502104435078530350984275945426694094,1897361958000005980209317540373362536599324474290445015683407493419617344107261903,212686865177167964631703080961911336912,212686865038518680231740483573186867153,28272896385815518563633486081708022837767797754855549794798756575887437778,3451281297096620918412290781458497551198868669813137119343420553539539,305894244748919932557602773,1897366487754289646949530063955362893178942887566634577428952869945412981000974296,3451281297096620918412290781458497551199007326351534793561539580211166,1897361962527672924861314939351556699413450298808319021870682934125298991464656863,1897361958441785164376355110443763891662331622550930799781687841164577015518408672,33650104151658129174497,275659882268902548737273826,290170534095326230542200803,1897361958441785164376355110443763891662364298963562476752737502270497777280561124,1897361963853414889712006252251663773223368626478760597630127616804119587335385061,231611567853126003838513572574103662543650007753798502995478804342502536982502,231612120087214952781407053282916370541140553853006308284443051405366344495079,231612120087274190945470616700433949431712618471185686775605860280446894419944,231611567192600728073285517981352033818678796802375857050511804558518147559401,231612120087264317918126689464181019616617274368155790360412058801266802765802,1043085767703293235309366886793558803682349621261414454162841581289352682241624259412950659051,23799591291723622903927784713551409842230436968849534660657432485990985102196036546540,24103133306133893071258950636492584671393313037451431460853028175012688896759350374381,23617466083077460803529085159786704944732711327688396580540075072577962825458048249838,24588800529190325338988816113198464398053914747214466341165981277447414968060652498927,2912634240064169548021730700456499610359254392224707817444792522418360681136009200,2971919789753675440078599044780947819180128624373515786232994805430412203511656433,3031205339443181332135467389105396028001002856522323755021197088442463725887303666,1043085767703293235309366886793558803682361595344329128028521907019248788404379176101440794611,8544958609025378183654333536612833719765906189060743726160587993236985312655952186280652231323636,1043085767703293235309366886793558803682361599729369312359815465270781343140083736265635082229,127329805627843412513350450048041846152638974197142438813377450988117660026113559387647990,307085753671212168977494007,754365772826754769422953653206895227905025370527412216,127330170293263171387777494160281713909585607274361852335851662772033910449266230591172601,1897361963300668515701858083526287866062640159637270651115786993508904687499161594,359164674671499327886983016677090297213097107946668921122912004368898086547451,15543189203363162368390106380223383551288589615228383839784089984635984393041316098044,8544958609025378183654333536612833719766053371499161431681940717989797206024756695137477354008573,1043085767703293235309366886793558803682361590959244304097865459713799253193490082968812040190,1897361963853306989040865510736892353207672960116759668539604047550719958753161215]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4883994090723544956240062372241989167273052371808118839234114290584011090566628807103737146282470755453679451670769688450021076330915711982130229614469556223427251364713677972623044608599912097280521746657668457069865838908515583185316062906067436216473549570827479919671500476682998336708913565824216248654022671470222921142731430361239948739798557175928995707904741928726825187674188762151881652149251281977833113094417891186803084603048953649618558525541948240333586028031636740440867552265803660574841705101032695303861099871848011413596336861893903917635708485739114158923522357660810810039226474457613237614549988255998168699913558724270680818579566280371596599485630882352285210580366404292422414932993863803891762815183234365011406902028783429281617141211906989112431087651196704604073418326266528019369802079460574041209885602562408217682021420516568320266632282386640621092117342249145596740166138408755134765584045098764529466291378173798000104697645843660005384542302306470132393955732645852800024494851369256426753053138574722295179340459834070375987048071842412913588135611891613312984668222224873440999705121973534060123779859773390330758713673233883914523918825990148038194690701347787621210791454792661575638519915495228654425173693830974044294114364357191355896976489647446688690157137866274388722356881231171824365614499845048615771418874224992762717570962671835292199594575352251318288133335728979628331609673575805860258845913240629377160678763893004585027672661684377288458768076977136292221924811958037729704937570346283275640629604071044890015823551178040816944374118881095227736346416911997282457689305397260894968703673195949346852326795774844429517847635934760742562275633965051906108596432781777814442570970486346315669771715431260075295467602476881723344710272473894916581443282534637537676814313859043184208401304384908298989397223000672686054170683614571052296262481683168615395405055832883620551533070282167057144083431185575337914135282112455213708529327769671151433397061449598103890842254800994623718246987933837948305463774199758441671883459252884870134301039364204520012550911125610681554940098240944392744176826796055465489637361705647144773802496177269447827901502974117234615581918380266977493825496873864806764080346300113685836846691825715640917637699872197068418619315622008738737489641614996787221461188536386000804182027700127889337802379823947496741585881806782395782419187117881263566640859173322493435065443874899029136355335363796783032397290826493390987167632498877940147076328779516732256290171157189074069973676636389993390149723204988267989883914422566395498182805302108019544999838857171539805852653060593114649494486358476827119049018977430325489489159963489107408096942655220862721926704884419781357803098263924992011594985569753088592472785284579112341491039231747304228425617242423796528037623103744522900379526770539457232421131123845867965448031186956477014848574972870822826844369029495965455418134204536661621099582698259130765070373546456660528359826553065900864527834591881880457617204038102081597391406209174462)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [35418919665189675905024,19797454239743702809986264134234118,24339485793635942417332294083850248,676484942584834843560889721219520619406771403783423443177171461861745836475711156324542176325262895853589,127329805627843412513350450048041846152630569001604834851665794830401486060962189494333508,2905223546352981311514622157415943584256645137799015402076448987079248291593924677,2942277014908922494050164872618723714769691532892020382569075413961780493078704198,2882991465219416601993296528294275505948817300743212413780873130949728970703056967,3001562564598428386107033216943171923590565765040828351357277696973832015454351432,2971919789753675440078599044780947819180128648966424366963176555467806254266527818,3023794645731993095628358846064840001898393604755411889390424982769917409698459723,2934866321197734257543056329578167688667082256532199936208121558251840126134988876,2971919789753675440078599044780947819180128651625204916700747985134372327619768397,2912634240064169548021730700456499610359254419476396947912545702122320805244121167,127329805627843412513350450048041846152632030681669905414311923709181604500044370640253008,1043085767703293235309366886793558803682361595343749216090574214324853751342339141934193750097,3023794645731993095628358846064840001898393618714658565031983984896900627019280467,96247576849061550050573752326711952909259221380477762482685481906114642701006189713440296329846665301,127329805627843412513350450048041846152632031216964027387510487388563338945649441323823190,15543189163555104066571099859380108172929562279924613058246101044522992599656966336599,1897361958441785164376354963303235860953326597032728810295844476933228481726984281,127329805627843412513350450048041846152630569001566719238643233825121675110754849015509082,855685300840944619018766642436153779059473898673309306675467234271289745734010653719272020545002726699099,1043085767703293235309366886793558803682424459280166323825723582722687208154506393094408056925,1043085767703293235309366886793558803682379561950581229453361417204326532913285846049919807582,127329805627843412513350450048041846152632029566540082701884273917287303916449529665597535,842214023359779519067678793794066980907571033683666958671867390985133459313818910051929786078447524589667,127329805627843412513350450048041846152626184050639822559276159944746192450929853605228645,1043085767703293235309366886793558803682382553278879003297391243901019747414998192082322927718,10714353062808517925247840111893453383607872297403369636635204390301370894005169417597552367186023,2505880816689469727835197812841,1897365583128592480416753317325004003042742885591373636935330876787977395345764460,249913362270612562563849539568848875629,30830530399284500837718460707811438,252573928623278292400632431446867751024,147223221166460401182059716551318348783899376963316167126572078770241354767588026966028403,1897367392379986813482306810621644763791303092935046296841137060603721025023914100,1043085767703293235309366886793558803682361597537250682616711438562187821452288471040103690357,24339961217017412576773608484188278,127329805627843412513350450048041846152639704948113562728269065612220598244093287256240272,2601385104194263614723171892753146514049664698036374562036912286642484239418732689,127329805627843412513350450048041846152630569447744979350845769036356885984015999388561554,1043085767703293235309366886793558803682427458282908827478687533917636736814694760984955760821,24042424903251839037792717451904349705560737883636035774336934218383160262573549367521,3109834742898240070094595469539,10385792149422749001145461331374313,8544958609025378183654333536612833719766421200357232748464129169652434558542528731368815455940865,231611567462206777164829295550700880692868129382903465234004424424721841336606,245252951054120384636087392799660192033,1043085769645991772119523496676296984747306347098454003502651985354153267442925622317982626099,170161305423332514079550207153865273658,20771703234191168591537002260672838,28272977357803775151956674681013573767588340236858151357855582413475066183,37340443892466804994377,25962752021863400093065534578929994,1897367392379986813482306810603683273642502215222501344623037486888402834571604313,1043088755346368916885493625729031216567140608851232357127117030008851349269395945336437780846,309522350427393520863949174,170161792894508560212138874424545718650,20771703155600364181283541454303612,4576211408288330110,1206052627795613959184244901320700998868553192651369225057500002499394332321774303860111651202,3783299521305050683868794794371,170161711675738468679994003219425669510,33945864616750719938951,33945864616749645869448,33945864616755014906249,299847549129044784972575115,278084522940432892753097100,304675871025422751275331987,291385216235873573263618452,302267762221753456221335958,231612009659252011769623207679082337999748780258061767142264869533065426186647,276876482852898336198144408,280504588657459513487667609,4090307440055771812398194143642,170161792894517030957143591850128486812,19489294687097786527825228607786727268117596930838807301367539079670316839446474731936,24096701071719736882810317157216673,231611567138672605006020207564742266884343415903258588677574286238944045511074,1043085767703293235309366886793558803682424464396804755124059837097794706395135243867921527203,85079273245348761317871070309357367716,8544958609025378183654333536612833719766421212338991044591672885762890572011579255096763369861542,967672537949834829546638756464575992965556173535066312328952201653710493164582707469966203650071841255848,7009505212930837252759744081735496880753057027417078978446253197036768796206061295731927464995816182347936171,1897361958441785164376354963303236592328653242991327393986389690716428385377006000,56522081345237462745175920413280067889912029743305846337491043807625999901365966360022181789969269836036487197108,25962128096456822802569694965969333,127329805627843412513350450048041846152639705126563080459479940774976895690876719098442170,10304583255039596334212659381973445,2918653654322000329,2773053392567967126222205530570,30505942512520507894598563736072651,168166490329629852186982615378999816654,15543189188885065325965096992300977071237658085093759340903823963866120443905000288719,12549966921803050027306061890632912232094571496302887181518482684756341288579332917916750358458833,10304662511008142319449672326230482,2337507671391592660293560709588,10304702164991035156711926851219925,2505867516734278224098147611097,13203641920893782702312004390577990345501225438,2505877188731221021283772412383,609280570173287881169704796614948775982919897551325465091712449506370339550416575655002781391010958422500,5431578165129668052771499305767661065485020290181710641223328147141913528941641286908854735266403354000110055,212686865157380271538707378892490715624,127329805983560329374070804704104972919807836965339223402107343474909926436510445087961588,26713804096576619524601,19148862833158561516751494022935037,8544983083300131167880087577207473754212220018649384577249584468074977600873735299876467071791614,280504588423245934653190655]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 435550944588565301658666008379492465015898753317848247966571331941133317961647109014193116439926237185870152732016522024555312789741450336759710504720146492799721303296633078026221764628322455892401359490563352710824702767544493469392173019037530892074256930690653728785813509697838340185221871626959990906711029780551715767087730280898830643620719733204282657104126448885863089288018688314889453859991158841142854064538235456411065127262931030615107975599528573762369901308085840734226467199334388847814366955191955856168493236511783473984266274090454665312111106032703198795890971797763155793339285833924668833736690161444151622997927596472611232949921911435303906267275371951172241541152760676127145410082157970444831408296594881170321885865225986989525306544151676140798573578859848155004301735493322674280773089528373304434164179463380189878788033706727299600283548767266689031056527584763078022364228771541572904585348313538608852740100344674085674690849860508406590845110810255318229303524998673227908068869791651108970549300556391028434438058360999903669282736152971938099058524172371730765455242771159003611981401682490978119942000274626098129605417331964692836894617524274541403325431990741802255474798366828784766046756891542060288187853741181046123553100822415925781611144314367805531116207285954795998993535253686438181960326732563462309087947174675445539722400620357548038511660461586784751689067269710180930914118659726191541180825362745123226131398025457240848852884271516201616802133655283485983945853720462004315815545113876980113899194491890667241576440533008042644716567305369518700179601732804868583863329251078152959788461218648410462874175911790037492320166963760438139818035029754445310836912209595475285128314644686936664911751101492145071871000433322198432928923343032446418700108765966582124901356029616016796885718436610649635811015179147975571288434420533965273636136011874474696177914462734740592195584671705689726688593538034343578293511330960360277087558389134766362895876953214032632222842610602879406100807031608109069757303746056410858138482804843559024582745854303319792002555666579548384530872727307280157801515993731031632329618358133932315749539943570065213560440938987878623233307506843490233196306433370889041600698370324165195700475981964390061646528030270639707973874084452250586284740944657926623095330307837738474610390582009013559669187539206491650743467843174406268628704002673176971554280870574157329728177452512020279071190546715715447225811223596189353855490158254498950455648047015509537354633803407891359990281392333099099537763116297765128989494653861718052375237651678771181383200379567085628671209773072548976786164947988746777158662070930666408036826563245267182589593017463842061601626310020435435936862484656701301069620474727278042444903929048575278724362091732795472092509817047914511009503892526635132705887672329999974201978681425994945164882714834150323801474592158785767268994632974077904212634292802369010308684359947468351546471101042696543252648162398913328890021206106094570265208723547264810901509796985519243526678675624160222893406441681939695309415937924581463757137544848010054395476562316009805597413638280441780730482406808844400532181427549087820278259662806929826476023577548887967361222534778405040433132199526962127360474242010)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [280504588423245939216593408,4143782301849334279,2446435512745099835387287155217,19428586284215732494358995423198492303016397043766376487633626358196978368963115168280,1043085767703293235309366886793559205760262421880289503225601058624612585222599984145505399323,5504970120841350341143045574417327847590510361608376417711671791098786828302149702357876705804019952635163165,33797696112044148240927,19473014909411644491352796263002816,10705653618169238001578309553945638113881010881,28272896385815518563633486081708022837767797754857968089231918789490062026,2535607095143641321729660596943,127329805627843412513350450048041895234407033876294178550294736572358987951906549557834496,164177913638909240116920971803905995546,7009505212930837252759744081735496880753057027417078978422309415756978095453154915499264976093298613619209050,4449996285621547942,20771703234185117501003680843969448,231611567934005843839965491957373644726610008050744349837043917375041260434380,8544979007238824881909404090933452384682503871672232697947696305324335814026767842502961949258715,70000301120711743518434842902975483685611913344094366244335107351975758542623035960297217660619109356,85858135906342243409804366747903251427125488232315636844600850214780846012709322788493181745898501116,2495970040458797361118137299965,1897361958441785164376354963303236592328702255611321689120720898565800396266943487]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 49589507449218030773827504068212457777769901806286818289458812538453760628600509523997170602940591575854568474357748196164715744436906060964818458621688806726662904389802767830208406128326553428140246027084661028422359000456231866667122549057101137496055998675750853338904891425477209959121458251587326455621901621372203188507735289376914007538001887407929891951676530709444904437590919127886316988416741331908264265539570839605197415646991723257042611708182233376807855134474865683132812656034856426713980497330650972565041697035216556948979497908750718885732158900719194676216249991510028071991792736484138594635782440692116255201748159598941627185553278518427999428032229759759051729841491016861478311542133325070243308944124724157597521612352021835545162024168674771762848932359521868593179523326322151153317181359325940863852599850059482429031467166358503878215360912175103161124078514026774667974371781740497921310059157239556232358324490112073931346223846358905278426075748664495358313431731329020736430814418323621851269062638212253897343044484301209191154428951262366054534332443637643919825602951278077005837234848439660562067395205526669381307382253253772947805446003905068465206102185670879546311404894657127415216592037542499793058547455314356482190763698939928461965778182132610091362598701824087124642051008860153619206084963631480349074960790037084526934589945810745282907801178462741984729015045995111198418217651358294812920217778568690211540307726605552896795272618700281959030575626156531783296146661642975738633068166073385826406319146176744099005878687027409397890967014658001464947308922947692726822485823358751430582551541361213653915008273672122028107114613475624839104267251980383718773786654699584758217123053349115028600504139061020477295757396814274775404834316238665753775036961036419171300953185785479538696009541690614196795741130881161924731245355157113308989982526461032817384474122546026062590049111408103455325502355640423437634414774526937493269700962992247812413097057847815452813959222629774305524256776903623433137097941062425367537496409177557876350348104728532108413442412925865586242715491041349342839231886404625692466214329416132214274851719628070159366620855033522019227924365919368538077643275243156220993319852927638996175420446697634001925317873073956512887473349511062008214245085658400583986614752512821702753024754204067140624040125019566128629016840442441790641201740536801076919031368456525939792151668470168225605061690472180216206704729310874809836316351613418207956059371575085124088715275733819736622904525668797636656513705780614433319225567292378990728859171400034561034847470653493885158398709919045565065567175932362071313150546109654568300361854895652795303054816443007744480417925435360198600261472376866840882559258769270204207396820465265816263353029172003130162574447935002157550197290136205488218817244155371177244796930268018246864)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [104453772075310622438814287406757053107845934896644202475032632247414231846545595719583504656766022788,109625200910156179237421476558472503722410695111813,231612230515135109067664405591269930853664916976904495886088298649375329760390,127329805627843412513350450048041846152626183559990759090211419555412110583056148753167500,37340551996455952823449,24339961197672090489566136931366071,24015472386006087626070777938883774,32808594631026967679640055713871790968682891245424149984524660149697796567335846944508518705301769376103584327883431957017889,28272896476319072734370787592452837491041260748323849317378005337176487300,127330109599732341096228754882921806731258809712840805777204719569848507029170271823017349,19797493853822893942856396669334918,8544958609025378183654333536612833719766053371499161164122006972151427909488527516452831607338377,842214023359779519067678793794066980907571033683666958674425331060895318849399340009239098439906490267018,4215848693054027147,1897361958441785164376355110443763891662331624545584089843207717337245495990367633,20771693319792293485995134942688659,3169280050826692269940902639007,1897366487754774932571958812851291770711250471057883107651300060582856217615873453,231611567192600728073285517981352033856790415731628831367044819535515001566645,1897361958441785164376355110443763891305492476784275858055893212016644199891613111,278086146560292512091059640,6973078006633177174815963200512138367002465138105258283123939479609839007600227807212630868751351329749677497,10714353062808517925247840111893453384009950132366966838845098691884352662837426152890788945540542,305893211515041635017143743,37340732098655847691712,127330048876457407279710561693912537439651749871511082327544799946563510854652100938053064,18763304798136742704839834083710268330306495354654492182420288052055730120383331671066190300715723434208831230651262918058676671421887999]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 94321930235061908399045335577878419272000108562708158718261142537831717186384853868905207248878120158522420855339917083232808147582461252297695087545603696115302605939169025884114428608006509082343193394554747102987461741226977187607702742311167838538643085878307768025852577260000404231306666910064785673540580450935523249354414655774586679583037425167712042495892038538841584283893523842904165712647809777430873539884564814028940726918341609387396447390873321166189938236131525518706155702652459675089400196019812765511260626334532591659476949630775170280042610494165712870208212484860875512065900740081014001623772885398046846087603516848553777921963894193794808349621176644880398167920351881509837231989905064232373080710003449873349354253314798911679044917603734027865698302871930697481281502100221182511270861826512048977263701183596632348308301889831914360590167036855695183780026612953379738280698227570889273035347924578621838507448577827644942859660945598608313054169243664371238863115154518816505733752311820234310652681314676240983184227933372344169525414077963678969007198657273786408058005602877969721637333282647034374114969941713084328867112962386753313227570740575390891240657183059530093278807057585998384699624846531605494799317646648241261841569881833798778074046339559009769603052194813014559534004769360416898653845404953366111747996943613212994171507908142809343297733064682293863429432996502871132598937313764411026963177495423503505530313599602118838680913451841807489075203135725036290208213869846311406475492459736399168834680234226897341981802255949376296788970992699436736274698664031505101367400735039748231209696174575110626501970412497593610610097315386310305418297488056025774040788782098722459077105504472010835751530148823890544544185932288987424217797941465841224617995543355990734835678056882242382015370951332099826237317359408454493584737445979115976720647387562720382980557001292976354377945730465339705804536288301337261408232608873565707061171931213137202859611841581209117661507006528827056754911912134951949873647730292044193891702137015750456337930116317236937277511633133080736264434970023825623171273728583756425379166494438148617169593443939258993771696357780424056624649386683546916258372548257185341021118785648934148428825763765827027274310280398586501595524060866146414607759109518870132068606448518349621005631276403125965357992992062828385685767843327133220954319914558108168843383141543567013404659376391331067018679748496021879812367798617654107147459807601550995170492516900935113532733194850750953528355935854155705172792101029101907938570496740159015272992095083268130746680003654071291899002807818038528078943614671423927075566480678751124337253164193655339927951711232489961523843195791036430835862157929447225477882868748301022941008107004931367135230354724019479727503921097643997436230308416457280517586962254862585346538)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [29856974723799011426673701659522596,7009505212930837252759744081735496880753057027417078978437277750552563395614313866290287794573562625888564773,24339654167988837840328397263386192,1043085767703293235309366886793559205760262421514780360203739534859697812169505115923565983338,2535607094701207619554958095981,37340479921269728851566,231611567192600728073285517981352123086999787061928917128994250295612917167727,309522645683363088961091184,231611567192600728073285517981352123086999787061928917128994250295612917167729,231612120087279127459142580318560414339260290522700634983202761020036940248693,2535607092487183999544093816439,162184477570773288781391482681578468986,3644650234838872595242509940350,5761940516790013903565447402179313260496741578766414732283609734851994651446680240737302203910756901153846914,1312285674574985617106056442339425434187403,15543189206982659534255717757870220060626362290318336941269043450016894277885530945167,1383075042016571299130354170140893646206610,1897361958441785164376354963303236592328653244321529420808509927098224608214464273,15543189163555104066571099859380114164356327382926486886414283845400249109097497966481,2505878397657040688696755992466,127329805983601942597906159528493888737568834806375027218170096476261423123041381897942931,299849024255924980822980501,2535592586705838546647901321110,37193104151229019240344,35569592490193611896730,33946062812535436326811,31436170570650171717533,2912634240064344794257487216994787624653334953730756366109851230815500888974505886,2719956203573275398836908581402042931691413162333990499613316852666587284170028959,3297028590788556705,2505894113692731734072867927974,1897361963742380281896454165940073731174163212990773611974597000983278245844563879,231611567839646030504938252676039091911142958814100785718372364341749788653525,231611567839646030504938252676039091911142957840079652034323169388189354768342,2379064292859263564812347254271160418029489714577415290466791869694164377610958846,1897361963742380281896454165940073731174163212989637331568919884497324579352426495]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 313081810141484291695462076048991614720567035832661537309636286301001227558668566612976642443266891718758209590013730130962154470094628891865152608686404915213412179891198645639329511864978576105108900156707790232183801517310665121981105492255164532174282377816844758663643514987963414904842663287255933208694281819035673292098899824513370818492285821897671098297206045638393001002421386049912545674942662640882506495626995124565240032359414713222111941740037009356395168286128461389220265568564745649370727407891323818533712285042246649149288404568904096445154717511426178430570845068610174114286688903487155061721981465562742851919084482642109137790839246661232702071091089626723590498739729434064805333216430670752128859478792401511590013571095886198498238456946692555295647601104929805884388086465177984761035803802558112490307168333836702546681299285353435948162189342184214054605118073256665290335349954071428082532050835852680792006000846253826989128827740318694754526251554775734749850969779408962709391691849297981802212196972335440480742870886641042275427342708605840580496956878905168789776163898833291210890477830621156459591064086869883835346436981262524844701383543115037517919277089659519501586729822958982201823740191540629058510547823899160745262919025806749635660877991653739426913437694280866873794267002417635241365694798181898739687539784849647216088371695082183699402756245982604499496007417933895544866604662503628068042624435466118562611555148592599565091495690118045470166443226719845866425972941101216484517701607161934416641970617818133686296281163890231082602051746014731933361621057742503842103816081591883399390557702432862282465988729287839508836139881881514491333250549369722750052844877716105493680147556186042537859485904395738583794817345578685636322935233861289443061983428198889833058896503506339459152814251494222508803394227293858047626363584486691573238125636161448387946514646038402203132452238134272377070031613049012221773450356742820494152519642234204102277141694314159737463908033948136265431034957888106369072607896373880098854502376292987754391844861997271265711910565908303751546590650858240643477352282635817752531572618882227116757897828665639068027902446622063777991875834442109461525786311102284579607733774204102996927211198160239709080015757315747914947668851952402330846625042229872594292035715368826821509594697762814628024467713264374974766507139375766884001463544217621037213212077698531294821448570364975472498195650004661872257546561280536732569982488015489670195005701476591595007916736128332136637995428175789002485349557414055214698126808583827199972898365224448344228022997219582125696040643621777908908979937505065962329097408664860289460837974730025295904722962397294860105166566714428691300998416850691006268254205930088621726458929542504813661522790723135085396404935067465886411963897703311799247269714128239451997716829753093669732336149471526199667810298400471188431242575383496909)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [24015403015424706445376279420254216,671993422954266399065313180470865215770325971473895640096290775936426415472885906550667265065361068636188,1043085767703293235309366886793558803682421466125526781101832153255850174180025420947792017505,1897367392379986813482306810621644763791313991276763545341420481483838157753366736,231612230515135109067664405591269930853664916977498714358942992808657233590481,3763492480381408793662777604319,4558194832501618912,31436512864013061175521,28272896385815518563633486081708011945408986295362429284551794508581058786,855652491812846344331023447477477646576300906667123898735019256610233843323541660847900270522021528418531,19797899940475414736126227394312421,15543241089076526771896078922357562780601311742317077587655836189629716263350014261493,1897368297448150631298779894941701384231695073870357862670290468559637906000230653,147223221166460401182059716551318348783899376963250814302931317596434166189662281396959487,10714353062808517925247840111893453383607872297403369636635205054915348978213108689871298716711240,28272896385815518563633486081708017393249927614058607235499190349477132663,36602538098514862848376,1897366487754896313216433129685958331669795995512061269570452471308801701879691642,231611567718387154974899329192789479399818873450957865431467992834860492208509,299840168900000091882535296,231612120087279127459142580318560414339260290523166107691971775624129312405889,15543189205172634618606269231757875109254700750795741805982975423367725005440518404482,127329805968738942172577179670969352412607486672951190319924764234829539126431401827580291,1897361963411595265630191436763394266272629910868339985496146962029019218108692868,8544979007238642727076983316107377281217910335387095780848116336045086287826414260210004631959941,2535607095586435232696021531015,1897361962969883492853577125082745722467023551682066991346298759964298214391101839,231612340943076657716685004547363727296970497911926261456636910493493218982295,1350403942564537833399225727999505953962407,1897368297006115345744178004868341004864921209345403708191024011174073804748962228,1897368297448150683955729247291263925412218528324759241535665081566556410293991905,8544979007238764292069479563781388372945843252807206803096692698211891687390099062516935780415981,2552294539856031521086312151721333201057396788754906707788321600757123318651958894284469460288573136457017742593057143295]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1514973131646119866974683811295255777581650508101438780546132517614680781629524739118430244248624422868994682362949937210590264503830415581546322880203844794513280780625232883116419610915353593915869113995698538067324830854206118954507325375926004842916739056536795261694136494567341409321622736453716543618397292272437719149177764484641597255071486398034746395861463482633651445466416014746026500083433773250846555306182282766164054692766230762340855738808709536449811421755479694201945944711555132098664022670200687578573176120661948060037723947645542599721950690044297352020324937723153848004174856453366172922316231793040022102288771979904345049955946277326442250007704340458267070530251807898313747708199737408733095275767602289711534884869131450449235445929416734139819696256900794925111785690034074568707701898325214960732995828614728895822539724441486902421998315407977688235249144539235728976608132955440222309108487660700513520717590399379514714034408431894466270294597964043216535966063209551912677472518628622620145045297548687107545183526863269892888800126243230707307858366713445311670436006635225327654250817397711825476078718363297318919063235546350415575285248198965153993566500879311842558904744871896131369640312124203055656494836439406314943740932231139803652138564214666233037968353685374136562453337040971538884841871801376779565494584684864343993033539880357640595039113402518589793905500000958249523397086594465275845836044685233228355388201947852027066285901805582109953944408112728154461018092124038790701568839916735935851569538011320151332983887852634972528576291910823535694979654859220990162667678775996844724031914034318616257435718971204659744413817119853091247910864597625735833432988740149625791370101412266472312416735841394673203785888050393509934036262864720776852740655518157755088213879109666700275392581687663897329355160192187062919219490898205723393791405011317183364718946869360966828922068283994866323126626134829290820981669306696490398488861534901641705389223830824431373327976135505368593208461849146699489468718626155996617178373862704577188449600886490894937038711679942107747277828061501499602379247313203551854969707560733073490468350178182938198356807730285659994540798622550155581859800686452592995943570224898899541717385707311426579742085480921524047431641254583342240098214208779000276798896285389422840345131400406159214138321099045429418406383991030256456834606823815473410735620628559969203528831800795959643529371181184795295196975900748643560580696514568334409958554321660996851936016639030125411119282213124132706429009603145038769310719471038023226183206155970734593563900539314652264624653476105124971292177283115286078984417862286111409966377760296548063672205263041993497412037119082851395596817821124236494656709137707776351858065093674107951364076655038760679090309401791106228735935236861610658375566426972304084832480787341533142297138458474335028081496580781218256190629932158874809588602734270203684676448816931430268020287535205405)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1043085769949711665795609011595365670137776457589008007035036764327844528135875115323258518075,28272990837777912318931274969160611242305968983312064075015269063160969814,15543189204263702177796154196993998516607270067307396370948642944551073087282245220952,231612120087193560418643806637368699147585814118915439646780518652051381500505,1043087760395939080435388921386657073021144055802813541868923898528537531999353923910350355090,10385851542738455350479259406711446,3109858921414632362676747090583,880301714123015026721616968751249048715841144032831039494983274657032083443399583180898866135329122368153,1206052627795613959184244901320700998868553192651369225057500002499391914322525093215066864282,28272950397857911592971582968637980712195344529702972327704643877605423773,2456351124088754601756335946398,28272977357804578743611377635653067731160268185657287095469763018722589346,231611567677886350502034413908037001389025174772159076939357532948737811233443,231611567192600728073285517981352033856790418327816874715715765969560743656100,28272896385815518563633487908897328934836711432896782012324188864197376740,28272896385815518563633486081708011946073600837955758504282646324660091624,84415795567535300005750229993537190635,231611567677886350502034413908037001389025174528938521540880299578757076695788,8544958609025378183654333536612833719766274023914993874112367078279886636842273140191234955721454,1897365583128592480416753317307042512893942007878504641532547519137962054860618482,1897361958441785164376355110443763891394722686815514914311888707997760973377059629,28272896385815518563633486081708022837767797754855549794798749975864687418,1393965406986007476859779722131747117251422,28272896385815518563633486081708022837767797754855549794798763172957207529,395289857729989622603180370065093580341781922491421682634514298497431188357547432771910926564820345639359365589548031]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 48787213595266215724397845401764393728091768204094024716945693606358351660038565003714803600618197957578777133465759124361590148756283933582739879014312496647159858089328085913525250633731884590553580708601975609106262395116172901441819163839307413631304038639617726022692951580986237396276314482535283960962997786921728681147137537251704513579906695951689960253900447255888467024247210485161328283477734197419220534491209804673106916660244048886735998342355308645872606525426661183222252801961862024812622205407066860213353182846906551672169335197047020493302941138344836775021976182375617826639498304692889040654543117909410003077049231727500080319526256490941284410126763257673097258216425399995128528511002108015158051353045951991322839023515873901871032808798068534510544366971926754113137853998941779269936105841195985244691035327461866676610503415631890860756242279471023473769316862785586053527181449648327757073746196345413648569154204621191813649238754945353165939506440603800704423470503681962256106050148420729784530382794204957367822268553144954048701590555840139213654965862381863120743774332309831653138255178616421259431173650800227740347309718150360935044515618011247532340507245364613155249834761335116161590107518199778756922166475726870064162393547903653157636479588545519510995952160932005458263500199035263524390186721187692031780080265585617900960347232989809021187603061676596403215453122612053884889708862519702479761741572552496966656374435871653849860918377450170856428551709124153661584727249720778416684322067334837743823712417688300466091518662156892518546423159587394326274490088222900373019104438309125804631014934782403023675390698410190308486819680340119587600438998849373244210126368193035455812436660282733908390396003342482105468916394977474562931649092850334932411023052075875791402288995087548802926653343779780332195818883415702126226214903936485840623051490096747869941200875483316515346610979161453937449095313963251494043621433246910501617684209551270516315816075087405585652161203321858757432913553755351965383071619792095359299587975052050324680821729734519852544842353330552511436659255599890527004359880784068534779028514158573060408943646333926677861030335490395338736485113188914092816186248368235886334932982761931659572110036655383210738820790666700862164571772478444032921947536384454715976747633450296395342615412489719838700772987182492075310862683522196589158963233057065642461823519720155904456496735480465057503941357939972864935153813459559322121485119443288340571171332612372977444755069829313012662933942496312577232584906507516102284472335123439124668860007774614605042303205871417599523392366965676156491836054453348460885025823879997559358696699501390382373484556264327713561287220825081910099329201418361654227729921726880017094810751671209531845825912825047713862288231315066492862281)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28272896385815518563633486081708022837767798220328258563813360668259597608,28272896385815518563633486081708022837767798269845860135228571664224566679,28272896385815518563633486081708022837767798071775453849567727680364690876,231611567192600728073285517981352123086993801641725241106445461765969408802248,155201738490938273816919874885167199304201576897788420720123248607622606158918628061327539423366606961052563051909926202485129578867761954303]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4138079659785081670726497246805506916621793391435244041323396289117221260324785751340419059842714466808704377283348652121233613690600855069271497909430791675399631793426915828279792245408678633587112548600571397879094050091911332494687175142494942344124495598206230580654309135365077470488509293708105862183454594140343208370930282700643435793858200699925857963160262196488942026168366907071871214405865099587355138478365385031021533892692146693901607743265488489397129191526203767541912201247202555855997314568267499780207076384236543073693501646972125557038060430726946479109759629408201210398372915970362226589950604308836833975011748986071436410350007032050387028684919805333231725557848351677762212878958405124371834392095206646405796970668367195427416198400008100043502861904453075799583971853474737758718408493635612123577009679641450412641946972175863459526741652977331717434402243292901459007832559833417769045581937385453273304980262022950891531155620888087641406091283044048693037639789173647414389274132152922520813834494360600513149119882406567829155570690177189859200611391694845052297304310530873156879668758969708420815260523819383793135325750998873369828701493075701676531581231904010751005285228917180929134549491693377481030528788441852939508246150997145331603153946600482057560547151630406486682166367606491454245392886981364868772407315203005665535003701140807477439406197071479151484969246328120111478918590513227571032015841502489893106473139483603618988922655178487425607989881576374140602856934013105383623937562437626706405946390304912144527178827165167100436761772759425746381545206893100818144829792341268325210207668166623326430700966674174578361313396523512504536696905360335117468598722504205331486001742408823514188046556758968108248370384896331851760892876215945784512206950128337805366624700952608096393733537777040645033172811171622287017441822526135245976623018985262602106910890069087380774402048762563394500674574324111351787572386761850977788189399334789637346144714502043755265485359901577126964829048146596326329966542684807535088841308469959435965045032735293020089708369379161759059207973077174383758127493161487854136809593932316790507088431646357819580705336983406915973475916006393985245144066932145970058112659563984735969522908462751872828530252358143564504685027091420403620323630773459012470485660620673692126653060486558639194088133032059528100688966117712888903497879737158329738743370826068421104039937437062349871540829371287097481297892228686587268510731156083240483867046611297925378968781534353185803073790289511642781821739547011364206420419025056839353517582525236581718707427006389452177446919249120442774598648036372675492471972432584586426891683366212470217)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [421298986461989858204625339533508001855330648170548964763601157908]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 277 s23 15872 (Replay.Compact.unpack 277 15872 30843106580302901835949004622506458588110204307817436884669625565095613057762538699002307939516998969777745486141675430762151992190474579002789941676152512227934351884479603559737204168299411578813491138035609022438992248838736808109156026463956511501572250864930605153991690944245484771926268595548569344589574366271697076780057540213839891819271922185965698558427324136380440189952956019723387699395674613566097877451493379514295966719121192305233695088245720725990629437455334536350387075276392508574551545593709772990020965394396424503733046721024921261406849491271607987704502230269830140463415936604097387614190176399966607906672655219158834871316749536156109831208394687300107269737959510834914047025737101758775769147112125650550146837872424144854379756841280446067904250777708166135172177826533174885557595430981354572817043353355956943397628985700042384498538668180838299631042511210159974792525303947555704600094875642166851123437411546586175045457449973618092676122168838568963953057352300241269798399021658989950980265413975563396614187378648813364075025825347021015215663108885250576454317427019616664868074623288517246739100565970895948202455054150736896017361506061145787433040737777130532236916864255750923225597875722884479397685785111357820262408355292235319794209856566688604804504414891351745418866627782701126908056524444830239643101857237548708211009767913163336924964262913500940893212074834115019734849046957110651740198960670009094357971981029954579000180682525257)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724117706481557373476080679928637315582676403431824949248 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16148
  rw [show get s24 16148 = 116244402085899461818724117706481557373476080679928637315582676403431824949248 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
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
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 87 = true := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 71 = true := by
    have eq : assign z 71 = true ↔ Seen z 6 1 := cell (x:=6) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have bit14 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h14.mp (eq.mp u))
  have bit15 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h15.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461818724117706481557373476080679928637315582676403431824949248 : Nat).testBit i → i=30 ∨ i=41 ∨ i=52 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=143 ∨ i=157 ∨ i=168 ∨ i=175 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724117706481557373476080679928637315582676403431824949248 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724117706481557373476080679928637315582676403431824949248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724117706481557373476080679928637315582676403431824949248 : Nat).testBit i.val → i.val=30 ∨ i.val=41 ∨ i.val=52 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=143 ∨ i.val=157 ∨ i.val=168 ∨ i.val=175 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
