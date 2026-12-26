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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 2348851203)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 1275158531) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 11545744547843) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 79791760533807327459983364)) (.fork (leaf 110511187370117) (leaf 7379454313395251101828))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552966797))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 18143082815497)) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 114908697059469)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 45631141994499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46732801122323)))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516071190675))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (leaf 7822230218758660702340))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 1253401)) (.fork (leaf 18143619751945) (leaf 48930482233365)))) (.fork (.fork (.fork (leaf 48930482233353) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 101715631349911))) (.fork (.fork (leaf 119309428007063) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 87421711769747)) (.fork (leaf 120407194837147) (leaf 120407060603027)))) (.fork (.fork (.fork (leaf 120407194820755) (leaf 1286173)) (.fork (leaf 18143888236565) (leaf 51129237069845))) (.fork (.fork (leaf 51129505521685) (leaf 85837127663781805736230924)) (.fork (leaf 121506572230805) (leaf 121506572181645))))) (.fork (.fork (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)) (.fork (leaf 8117414157133615890572) (leaf 8191210140627843104918)))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87046200935750735069642768) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 123705863954589))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863938201) (leaf 8265006124671624741008))) (.fork (.fork (leaf 23641983311875) (leaf 54428308889603)) (.fork (leaf 23642117529603) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 99517413499013)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 88859811120685952352403462) (leaf 100617059360931))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 57727649128485))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))))) (.fork (.fork (.fork (leaf 96218878664867) (.fork (leaf 129204361732267) (leaf 129204227498147))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 59926403964965) (leaf 59926672416805)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 130303739125901))) (.fork (.fork (leaf 97318390243469) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026184060971) (leaf 97318524510375)))) (.fork (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 131403519221903) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 131403384971407) (leaf 131403384938639))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62125695639569))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 132503030849681))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030833297) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878437907) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002857884217955877012))) (.fork (.fork (leaf 1499191) (leaf 101717107957911)) (.fork (leaf 105015777091751) (leaf 135802505339063)))) (.fork (.fork (.fork (leaf 101717107859607) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076653868811560468630))) (.fork (.fork (leaf 101717107974297) (leaf 9150449853405299277976)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 35738222026805)) (.fork (leaf 35738222026797) (leaf 68723839311931)))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860085)) (.fork (leaf 33539064438813) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 68723839311925)) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 69823350956091))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223)))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 48933703852103))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 114912455614661))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (leaf 5167996939))) (.fork (.fork (leaf 6107521035) (leaf 817072465783336024931681452042)) (.fork (leaf 13758980235) (leaf 15772377291))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 8265082710607389065360))))) (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995624981)) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (leaf 123709622493385))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 123709622395033))) (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 122610245066955))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 123709890977949)) (.fork (leaf 139103053766869) (leaf 121510733455517))) (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 8265145767599913156766) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 53332555800609) (leaf 53332287299617))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 8302034753247350751392))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 57731139264549) (leaf 59930430971973)) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132933) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 61029808136231) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 66527500509225) (leaf 132506789404901))))) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 61030211084363)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 110016824881924623630434348) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 1957999) (leaf 69826572574827)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856946225)))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107217) (leaf 9445818464107210014928))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818463007429755056) (leaf 114)) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))) (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))))) (.fork (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 114852675792889672658419804)))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3211529)))) (.fork (.fork (.fork (leaf 3326217) (leaf 3244303)) (.fork (leaf 3457297) (leaf 3178773))) (.fork (.fork (leaf 3195157) (leaf 3227925)) (.fork (leaf 3277077) (leaf 3424537))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162395) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3391773) (leaf 3178785)) (.fork (leaf 3309863) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3391789) (leaf 3440941))))) (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3195205)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3293515))))) (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3178841)))) (.fork (.fork (.fork (leaf 3211609) (leaf 3277145)) (.fork (leaf 3178845) (leaf 3244381))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3293535) (leaf 3318163))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3260781) (leaf 3309933)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3391859)) (.fork (leaf 3424627) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3441023) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1138823) (leaf 9663807495))))) (.fork (.fork (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572)))) (.fork (.fork (.fork (leaf 647175) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 9664323600))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 10201194520) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94568603549726))) (.fork (.fork (leaf 10603847710) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 11543371820) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 15033172047)) (.fork (leaf 15301640271) (leaf 16107044943)))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16912449615)) (.fork (leaf 17046683727) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩,⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 6 (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.upC 7 0 [5, 3, 15] (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 0 [17, 23, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [44, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 2 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 12 0 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 45 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 53 3 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,9395408898,5100507139,9395474436,5100638213,36243148806,37316890631,39464374280,39464439817,43759407114,39464570891,43759538188,43759800333,46181904453647,46182978195472,81369497767953,433244361363474,362876690927635,362878838411284,433247582588949,433251877556246,59379265671192,182524567982105,332092513292314,340888606314523,464033908625436,340889143185437,464034445496350,464035519238175,94567933251616,217713235562529,94568470122530,376077810765859,19596021796,23354118181,57720213543,62015180840,53959954473,62015639594,57718050859,62013018156,195732667797550,195734815412271,230919187501104,230921334984753,195732665831474,459649822396467,477242008440884,512426380529717,442056560644150,477244156055607,512428528144440,459649820430393,512430675628090,24430153787,20669894716,24427991101,398961164933269543421546559,55033827392,63089512513,63086891074,34536232497912903700548,178141553659973,239718501879878,459650896138311,486040249208904,521224621297737,486039175204938,521223547293771,521227842523212,521223545458765,21745864783,25503961169,29798928467,21206896725,55570829399,32174977212080062009432,208931102888025,208930563919962,477245766996059,490440443531356,477245765029981,472846644777054,208932176760927,204533591281760,208931637792865,490441517404258,490440980271203,34536448719079703908452,244119770468453,244119231500390,525629111111783,543221297156200,512434432610409,525628574109802,543222907768939,244120844341356,239722258862189,244120305373294,525630184984687,521231599505520,525629647851633,552017925083250,31947657331,33021399156,31410196597,33021464695,31947067512,31946543225,31945494650,33020809339,33019236476,26576785533,22281818238,3664450022650534889795930886271,66311590016,67385331841,65774129282,65773604995,65772556420,67385397381,66311000198,66310475911,66309427336,67384742025,67384217738,67383169163,60941766796,60940718221,56645750926,302267762492004626020765839,274910391472272,266113224183953,266113223659666,266113222611091,274909317206164,274909316681877,274909315633302,257312835670167,257312834621592,257308539654297,556418657849498,556418657325211,556418656276636,538822176313501,538817880297630,279308438048927,266113761120416,266113760596129,279307900653730,279307900129443,560817241297060,560817240772773,560817239724198,543220758712487,543216463745192,279309511921833,274910928015530,274910927491243,274910926442668,279308974002349,279308972953774,270508584964271,560818852565168,556420268658865,556420268134578,560818315169971,560818314645684,4107749085576597686,30507002302834934255472677865918647,379611858025047785011482809,3723878398533908715133967536315,35421856170492501987517,290175846307156131593326783,295012731564574974149791937,2416686261896018120986900336834,25962752021863400147132925538177219,394127675786517427570020551,295005647204103767823323338,30506011840789485172599468301488331,311907879299243541086212301,23909610725211147210958,2416152784,4026765522,10469216467,36780085461,38390698199,40538181849,44833149147,3490025693,4026896607,7248122081,11543089379,37853958373,38390829287,41612054761,45907022059,129756600832236,116561923903725,116561923379438,129756062912751,402469848453360,402469311058161,402469310533874,391704363136410020340699379,391706724319651455163306228,31289353326164871090421,33650536567599693697270,394124871286943072905269495,33945864629959086248184,472847183614201,481643276636410,468448598135035,481643813507324,472846644646141,481642737668350,508035851194623,516831944216832,503637265715457,516831405248771,25962752079892577304348280902127877,25962752079897299832976133247766791,2337514919485463383937099796746,101210296588,696978714916347683765328088780951430402321,2476167837747515523381427867922,2525699946428766109927489310995,110874169620,86178107669,37635807919851809476887,2079954478262363281442927644954,111947714843,110337102110,111947911455,110876397856,139587144321126226558567657786004550357399794487586,295010370093067964573847843,3733767402735228284338795843876,114094936357,29856974723800339790458176694391078,461828554846805744978694440,473913975381508598435877161,494455678061052546466844971,113021456685,82956423470,3050424500902124420003460845873,116243075378,291385511383846930658562358,295010370147117758516138296,85080409585223917500413821525277937977,278084965896596592349352251,3268312835528038054057002471741,291386101679666085457367359,85080896343200216257398988732896514372,2198811229291259196762999066950,102286266697,113023684938,102284235083,2436495720376259463441191375180,297423793991242605182685517,2476152119350389037211321176398,2436538037502888989452999004495,102284431696,3773395991840173693419877044561,696981374102783336584288512231770890441042,110337495379,3119763651097492908273139454292,696979375635865440794415236090395668844885,478750269027835068952154454,484784271504135513069195608,267197991683150166724317530,37783490022612003590493,2535609512110016986025940717921,308304126367774272855937378,162185370026511246986551563982979010915,113022505316,2535609513438380717716632736101,3783299521305122794240196153702,470287788290532664729211242,470277161668759962972721516,67797605706495997883648211980384342384,309522645683378482124132721,24015571433298488652639064568369522,302266581756288517379789171,105505788276,3723877189608053071708579172726,461828407236833154376339831,3763492480381354750471275680120,111948763513,309522645611327497235796348,3050424501049752422387882791294,37783526058004213338496,102286004610,106577957251,111950074244,4129922732009881355041239863685,102284038535,3773381483992414502928971338120,309522645737421677652578698,82956292491,3525797111177821447951515521420,5397352080218443683328783474561547331010957709,4169529558678970041954773569935,299846219936483630902153617,3723878399419406515654096589202,10385831768338971542009828030419348,2109671086638305654581802668439,696982703330274003277621201394617241899416,297430878405763610013012377,3050428136091370625695795515802,2535609513438380695724521132444,3169281252668854067275066937757,2525699946428766116524558979487,114094805409,2535609513438380711117683921314,309522645683349892941975971,696981374102783336584288512231770889916837,26043228021892487421968038046601644,3763492480381408740881655828909,302266581756288516842918318,3050406367162458202950262493616,309522645611314291016176049,37193104116044647141814,2476152119350389026202514788792,36602664210315653419450,24339961175909654795021939850645948,101212262845,30830530399284500837764638853992894,5709671416649757704383247672157579768784785855,24989077542822864908519858592584128,70456386216624323759461067773664432580,111946928581,372358007887384040822149575,43204940494870398008804077117526118857,115170382282,461828554846790351815905740,59818018515166774244110451217749119440,3783298311641415349487571767761,3783299521305122794244491121106,3109892780192018727675566035411,30506011840789780536677421982454229,479948568225676996370371031,3733781910583041524623105069529,70452816175774495827795735522111001052,101210690013,479958604479581744309408223,400169500385016218778800608,70457359891139638563532955323616924131,696975387951878086046353748768250269405668,3060266366442401038075685769701,3733781910583005487027845075430,30830520495764186410572067213316584,116242682345,3773381483992360453135567294954,3119763659362643182769737044459,1938453072505124126963317885607733932200428,696982703574227489305465605738508566008302,30830530399284500837764636974944752,308312981777792938081489393,30506011848043778176258150432543218,295005647204108173386584563,114097164788,37635771961429442105846,2047375332365407694500056957029573159162359,253228318989209752806616308309103350269,696978715322273227601225813210044405649918,691534197451538212185811819491136114266623]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 127997621341957834382513471828564929703998220176356400162460692995961353048317343868883020088342076195915927085448500573633182918126116420880525632466435513689655919102980408910288888609666428232943415257884639492400740605999168513107140471024535416061122801474730188589421635284108274125932520291160497224073591259591893057026365577771191742936640735890971982773598258038484026673445525941522023761715013914390428361572264059166470542222247986170316760462848454625827429365669953793396938847943634044723053067131230377260207315990654959524932170135105919537914115524918747603924696498740815886879871668588951051652745808032602358036934070268131552648364854553040541356358285324590582515455471691469272763171607620709029072687399070850985551930656783013656414698313957713370696479289361287787758611968007214177151370187074168019909981921220472380447311155236602882162513588447031081750813486771460314243029804332175573431065838814470020745877491253457077332156773107916751365190048656930768214913145537535378671214404219620397979697510724507754857694756343870122104269098765228587727625163639932201828686187903772065368373873848591992567271852605287863758044704664566355717783626736170732128033875691165070746620855192235281264069749105016967972560269339755339055974309060839031790355809429018324457802194462260096215049127682041594006252496319196388849153715777984052743746950431499703274429505487242817296104052601377281061101087561846365414896274195910536721570434888059817814662448633105610353974476176617495204682060796445221791191378951037150626034040064240403771336894187149185729088532467781195881258786734709780804206249031074864399615781968696940276568027880276966457840930470305916069070436609557689793670347742415441166125304547513495122587614096478414827614484979716920781116715744014037295867641864366440065385004979096394220962117873644915261314638901407301347021927938309789348305866833784502886576193247421223898574847769875627135947494514383124221784501076699651235583754779783866223668071882107216657365014958254993986372572755412883555967285172280518538088909512196305966663010073245601693324583149334053115149948223986272738946698992881655764086322597969282285090818347317063780035928452733460237132938891963089917938756041199134000271214985194598414646019382335692233180073013571465012174579653622135327568848859482592822945209949605935594247158825282747989775958689999716168157085145219731539336197428309196260200867916008318125945360634555463464062010843475280269781534521553096086743202942225625228829528950633185001590697635909114965880184263300213213568086311260810427129733754723658742957122094814799239297684439285594388652256842331721548278532064435366748575580120051507406302448460532434503316910137873791600801113344625932408170889216391923466237318698208364337678895030462746154020720596186192131529335914360257016233591006874237221327660345588590534070503561406707148758618157240523140830830206996228721356378387350338839627192860567675683467401697222219110573358233082823296451479803871989969195563665716492468688067450310010176205901707873800476757765426038669838033796404200881480230548783989135915462809362809519903985798446931762675493740322844775213724384410248447810619925377363801141635723910554343009357958383123954594807128069873044497402300783304072688348936450878728593101515875602632641406749066203164928933050255972426746601721492551786034690171746015923262374048160488299520432449903934409916301842329586802870304132157867156697867111431903147344585440874251865769112190212368373790575595237528941637917149213579980929937459240786749577207783574614954516373855961622011992807382997974407356964660173748248262725459223859002907241604834834370583528471879743672052444219317915268087599858355410086424576820993884187492816990972793523158030196617859311502089829028855463568180117946511244085741050407376491943439577119334784838440443157785544733933309997826555168778109562267236749760949346367322379186900820871397783205777303337539801593031302568488726872400888647528835442713974139172204213744422619421728673977037196776189718501473774973670017188156426096342430068641320670458952364824109931753113915398643172387623932211807281313728940910239055502646501270581982850803433471066808739032052935568205852804118713435260799762062641071612551189641776686075712153692667906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535607095586705468456820969985,3723878398533908723922275439107,3723878398533908688737902825990,116242878983,3763492480676610742045980365321,2436495720376259463445486866954,3773381488715303467134850044429,84567298574,696981374102783336583550534367036677165583,3109852876785534289533020738067,25962752060549764298616001279070740,253892933046530587658666959617190629909,102821302806,696979375635865440794415236090395400507928,2080014525801965732134944946546010033033754,3763492480381408725488492253723,3723878398829110705295390937629,2292419178002394448254877134422637060821538,3763492480381300654491941311014,3763492480381300689674971222567,30506011840789780536712618435154472,111947452969,162184964378319173067663356096038965802,113021063723,3763492480381408776077034000940,257528946742000473762337327,4209121870120538982411681272368,3050424501787622185336264856113,33650104151658132509235,658865758646026166106214382461635667300919,305885979562621034839183928,114094019129,113020539450,10304662483201962970547870919430716,25962752060549764298607203038302781,295005647186089369313841726,2931607651213767676365062214207,20528274693986792055417305246896704,696982702843971547809695795325185538789953,109799772738,461828554846790343225610819,30506011840789780320504639868670532,24015403004543193405155310282773061,3723878399419406482655862362694,3179184781248341435964895007303,372366714822651027402134089,3733781910583041515824864039498,30506011840787714231125196656087627,5397335743342004957008384139956039195459457612,356648170878889568489378383,305895129976429694563029585,19960278086147424687431953821438548,34831632655246777520726,3050424501049698372594478256728,111949288025,297428516934256594264887899,83086648750900355681845256572353122911,3723878399124258614864468775525,19472846508453524797964714687369832,361484464525216039005655659,70456386216624325530816945786311742060,9317956058027188911068416241286539404453251273538647954032,32470161148251430589042,9220223581589710578770566136371729792775702976441353769592,99063206521,2047375332365407684828060050160025454383739,84415795448678549124518348053125010044,454574999821002989960434302,379620269776376397172642432,304674690433802035743036033,3179184781838709303918712459906,696981374102783361978372380764608531010180,114096771732,5709649632596505552877699659038353708949836447,696981374021574484519590694426090201551522,23909826915584906826404,33649779844097590301352,85080409535713575534448343484636205737,35420667275173707649707,36601258895891119215277,20284846164662158320711406885868208,23909718829193849737906,34684040540910610682548,33059484033738884518582,4540129834176254648,32321614270791040504506,25962752021863695295038104890938043,3763492480381300700669818606268,25962752079892577412450068075025085,295009337021325854984934078,37191554706249824998080,37486702611429177889474,470287197922664710911759044,459410703171527897864082118,3723878398533872701722326569671,25962752021863695295038104085500616,680637185043761743939122031412482794525385,30506011840789780536690616122512077,1125473186451626877995780006771354576774523099680019160,696981374021653709050014098948264025002715,25962752094399687247816819125555933,307100071101152816676704991,307102580236693209667310304,37635807906642369123041,33945864616749645894370,270832296512713941435519715,291385511383846913747129060,270830230225145316749316837,278084965896480041432453862,3763492480381408751883483222760,32470161148238543098601,85080409446555291025279223808734008042,85080734133499024581226028607584113396,34535655962384952005365,29517817253581004346102,406215605132538870822867703,360275537912893099765469944,340930363327552033328272121,442485446296811935570006778,442483380261475680100225787,319167042135229309839872764,355439244482743809409618685,423142632894712303955415806,423138205676134613663027967,2505817944724565500779637281536,406213243949297436000260865,372364058473490014717514498,297422908529495076428681987,2387028900330672466727415550735,1267801729533547841065361478416,3763491271455336935668464653073,30506011840789780194313689543512850,3763492480381408787059264885523,30911660032861337989466484223644436,35049271596843900279592537636475669,696981374102595161235098419262847787504406,493256788495342665231176471,493257378863210619048629016,4129915477421837873158001595162,113023030043,104430670620,105504215837,105504936734,475112864947218479671546656,475123491568991181428036386,107654583075,484794307758040261008233253,484794898125908214825685799,108727866152,489619974782594029768020778,489630601404366731524510508,109798789933,34536232493501704016686,34536232493499556533039,34536232493498482463536,34536232493503851500337,34536232493498482725682,4215848693054018355,34536232493505998983988,34536232493498478334773,34536232493498482529078,282920816586772556335223607,282922292578601187304149816,282920816730988899482604345,307101694414609308857602874,282920816586741770009187131,282921702282790828598367036,290176732940004500411257661,299848139496921533809169214,304683842775380050508124991,282920816586803342661260096,282920816586759362195493697,30255578934535570723650,34682797512225863111491,4863988760683451206,347484333773641,36602663928806581244746,2476171464820122279044031419214,3723877189607998938343701517136,9817716331555491812103613364081491,276876482852898319552910164,19797969280834683930549271726265174,285340734711818984811041624,98525483868,2505892906980809614469024879453,256316183369037590762754911,302264220284781501363098464,302264663006639271734514530,2505873561363520463010705937251,3819512132756706151,25962752096817538851023880478266216,2416735833167861145145346495337,2525695107773648276458404778862,3733781919733761615448401384304,26043881732822558899625518589285233,308312981777792936201655154,3169321156518168458377012188019,3763492480381300689674971222900,19798018806900064212536808675185528,291386101679666069619839866,286545674791597047582167932,249913038346299138246847887147439756159,167502525477800362327216208234809529218,295011698492852656843920260,460619628919076135833965445,696981374102832883205835612903788915725192,2347406355559875410397355840393,1377629194593401295419422526826369738511245,268409573888093161519682447,478748793378407555699512208,35569592490168375710610,19148912353176656261485665282659220,2179039251643550627919248626581,207959150584452423773197209,37635879973032500040603,20690504260255063308288016118911900,2436525944407211570107343934365,278084523102542686522119070,3733781919438559667073521161119,1361293647139202571793025113628148953715617,2456291877425353621063954338722,696981374102783355927101626065837685740451,19797929666752836502499743209001894,696981374021505136901748923785648957854647,3763492480381300689674970960824,2535592586705838537851002164153,83315049540807017343475764127626766108254620750782,373576969906822835255120831,625367261009063525255533205211560501327004936663739599424392991680,383169562540050763921715201009101655413551813586260937,696981374021505136901748923785648958378966,83315049540807017343475755662341385107510759035889,3060342538067312729345789694962,3060335275214119078536250463219,696978715322273223973710376501422668944373,443691420259010822885676022,102285612023,2535573241531253212169137591288,691536856150918693633862235484001953682426,2238416850724273468736130880507,3723878398533656513547049145340,277153449228916991009379161167478526974,5709671415985630722057754927676900710015964159]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 24339062080739427864730058669474036984992567571877149906565989741366833907102936775672200368851017768883674433000287384111432944493194988311609953712348641568964880978567515851396422399792734855848862632375133352062525635875794653127442533586437624586496237852729722314266605140304462582712594058767365324935639346018820953840263514695453058415306295722053735787537851446427957860575330881214088414971760409062240209298769588587829593057490216115964600704961381766150485717041852612384997400840540155295872559142214969689550259574102969735995516913323211991425010064408054221330495433483415841772848835011904203610967800945070508017844890172965491623282596355395455782668467620988654659280484951024504479448588694230018786482858887113799565995973875201801891927957432926822599590086815615119608103645274023042265356265895087856177903972513061625031810308361275720661453809536723228120955273523184358793173284501782647834679804396502007014506056240924755410857139905948562924459102735727119729494020925524831043763015800103304929484108383768975861053563653553409164123647997888566214898031191134310262289666296826658421381702294067788135057500586772885846185879909878531513901516050815262870604154992364293561401430808914985042531222153831656117415850217146700860618322384872723437394041133396052227671715095590126184907976994543899014724022897559650575490830355012447661299578486205095309999367369117187000994872105875336179030530800252281443705386711696964405235608858942577258551760106091427034954932340868231323148103274748999956778668620888500853376993904044984153252962988001437781505912420551686406300154224613003156296547443573201422885757656708178013902490995899704046827302408278252635795810499811735079036991234327111315274508764337740839059710189779183800494008505402120520292449882538469907467489428110723182527394797682075552013045367970361261583212149606831181430880512450067939625782895255245587272521297846561620570394904397057027757237901732998600435930345562836830267298163938554827888555849894462039104084376270799360883163438088597821004696859580933687489403719308623118340075978336051655512957142206753054808400189530998948942915161030161710591912698286966071507596790602732234447090350513859621472277144704539993387837842585871522505610297427773934417442379548969765863629901596343049642719028415748409980696311049923478262424762364105828854696718998485678741412345055458737265804526801755915226686559772140882082069961747642629627689518130781129016174053018251166677681227443279598101862022454234704807843192912384761305597223272775188343757187378699510851170096512330476417307984404005742462569619853779023863388452750194605056830390542886738467976080163030093635728579187131869887036588475925122555059704734966005662870196377729965592962323156228322625375997637959275368094123834365764953706094596862691360334906214839927378029557310036530211015997414952497479639404025770179760466183429278531262661605330783510170423467022423597789477271236290487521649004712371271592821991517143080671299934792508096534333128567752389927871024370248260575705882373972925419288263949347063038915725159211202523794553697991597896315716830703037430821861507602902411154934373169690533899083991995539057789644113581059183333433241802370204870147910451181993261655681199115435088916857000809847511182473344910393028061808602785372452347487305003366452082664031754904787151304894427991142060965387959471804598401734471872768069925160807819744164168426433932359660012210543210522303990110926932433889959359058218024272124914866291133865960590772237115953254394447815929953486726410072033721440775609666032665459120335825676259136130914487527983194270121742220380834774238289522468785524725826623226574081050342125312507925142412626367031626506808035791384586095818802331646520951826038020797522264644)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [16770857370669050256152377948602193532389823489,2416720116099134432634810799110,2416720116099134432646621959175,137392350042975216408001975741663647837767165318164,730407740523206884756173353980178480680405109604226079,77831563905430719480449824596855048864452083586088,3842681951956134581177951196201,305336926041173167380352613650516002301246059873178668,29856974723800044570495395517994034,24989077562165678022353925388538931,10385831797359241744817104956593205,4159633292952730481638818845750,2436545287220307378776486646839,279289906678997778231399481,2119595159429680167387459163194,36601637270827585770556,37191933081186291553342,3060313513663706087305293993023,36306615475246240863297,33649959783549092664387,37783490024808610927685,299847992139194520522986566,305890702469599640033039431,9898816217095866442381053704082506,3060328028448395935792596390988,168166490379153499568087575219468211278,307100218566825491315856464,3109858921414632362678089487441,37191734672094974874707,2047343430893508856518516177117276456227924,26043881727984345999176293940335705,317309547632615659758158690172641915485339541842367583,55830334508000149408110771583764796513,2268127411667122595333709861986,593522905270037535316515603550956085777507,470287197976725500236960869,26043881727981984815934859117728886,605605136940769452713223637410405281765065699351088590949413098620,10616439765618121019786262746371339938225984647,4282227697371994104678583400641466611057955981,3451292826878191990204617035566592185810824899076530753963069054063767,22392978635996709780170508754621593,1393956766192847479054824814628202761819298,4040787420632753455921579234475,1125473186273193690495435806302118689965776031868654767,2228552013379490587304383485111,4129908216044473785048301180089,83086567542033778560863185592665511101,83086567542033778560899223189804324033,84415795537766710180801705832625771717,13738631220989491523634074472511866071485289673,309522645611320897482626251,2495978505300808042925529109709,618735427528740226835340080152481718873680600147093658484227577050,19554590259432834626892473769661663,5069075544815488546660674383044441702711709098806769410639150473942245,658856453806637001160085835856969646347494,960849642022673975948665483648829238637248178561422584,11419266602074200938909577917991763968499258618,2278081712621663925529324229883,295011108088942715088803070,2535609513438380746313332135167,85080896432399607344587011642351162625,45677323562231731524274072920384882694458347558146,20447016297717809020825645296260355,37045314008291889779973,263883642161099218228120454721857393928,168831104168998273441974265222735893770,2069121502376488532262019579972065099388171,85080734133499017202366262940108363020,2337507670653596706381431477518,696981374102783328122250460749541778822422,1393966070788817973462393708735226074797339,1725642299276078537164300143813098487054235093021504174570319514899752,162184477412298826322712789422541313321,85080409585200949090504828480282989874,297428516934256610371114291,2297893588806168727225953850676,309522645467177110828193078,421300394004123960721452823222634192261599312444911248112983414172,1393956766192847474210855611192478591292832,2535592586705838493862751409569,383169562540012664923231360273902194951126705563964859,11062509097488693951017125307846798991126664637,11374730455193182340016615544832707070337717694,28272990837787153389660300307601066810260637544364153094992020973911217632,46773628239744313527061567220150364520458511914466,93547479476071523639147325544778769335245566055932,3138925056693471414399344230843254623861750394786042287614,2047306219324585840017152221104819561829887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3428483539755052917407565284015022158028719167979499764880296839796232993437609977999764513865925642739629441260834211681769580417745237737148132900320184024340608869367557253436553760860272202080500467242421943999435003500621506136722600845734234148778515849279281306939072936890542915583169730350795745063129133566711010525966631314023536262723186029514480560074726379716987557493874778122451641874927264327110819210026240172113509863942792994242573824429895479816873020362602187546218538978679932380529050935442243374018898965835879255086589983153781289767531850974783140049449189619784610089649808117896627668908094046133715985711220219938104498221236243479178801642967509389262922606211012836322039741573214250081895371806728212529578391161668127231472082760377564211778292654586377423371597932165629601716776935562895780482409106508384387382602205410102852278605027601515943598285798202311711324938907359539904082892940329174060427274985851008172862962514799807329476148144968295634451867999232320486236414897770924360005858773710605020682945674464398665523426987462623293284243870173570857193114108178005855156562704681883018265072640877510564651956777249327917563715148880564661167196974605029526694244884640674965229968346481542774234350390468540379282380835542057941492207732994444850147678670607160147437314396032996215408013305947373510655548626723412469589701557405157699291861058402772056523046638494139404414429071308621573695286746776188636493715646381270708295755496913898175853081681466327007453111599595080927013770587288301362799859532704412304339430079145820898015359975367569268856441580135952010132428736891086399702091453559746676295382222997065697802040069855213579374924446050373790628963492876136502097837543827821907190887987680148895229575197145377687348789975760518935572533458116472869145344458082906359428937224289485694016855880142401897251749265229577617693561911846850249462600241168157304654802928564318023922440596509475683398428345742799220611495974422326623403475932892926027764886095562516281327919136433602901591409795190425373245081552153474031112779494629611848775072475571979553977622218758447617951641055794233243407520958928250765399114459295362645000158530175400996934859454240524104912738934086445591766174851692453181866183313157140765639640141612944727414661664554859116654391979289626410853252642534644200479188174523770873240250068571432786147476347813517858606491985082608596520473811846623116404882753804118730632305136363883742801000218029235767294380321625303109349100160147069676260834714366795207300806042175300819412719878351876622762206229317415378919286811842139662702986148805727342147897034855394050411841574962864036587262704902655871548379184141882566536928295225628722645630995225544614815557609202078967686568261140319011233227427766095946780313030497619712173025160758828498266368047032492268195912638169125748162146368011245777016978926230309971514926292406853442864591810387374030615839127226852836193188039968339739770839733798763083313374017564017149666845546502763385378601358770787036563601778350474691236354711345515027908180721776361384515749901)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1388516896887678726222996641882120607733278,20365995605281247586097345128961571,4679299420362682345714284692895780517273042988220226051977236711728752528266595526614369972251581186235635264,631633201055779883844005971854961755231810,718411366051138061748511401053657867053705145410164378,88065911639434790896338998162613212865973890193052,573444381025829778567898823495866201311934599620106723277034076636537684099695803124904252590991040517867,5709682307679990442941291343284903423822796535,1350403942564537833399225782042702287705848,1747775317402372344328459111946112991106815,5709682307680071592390374684877676746204813057,3451291179365035472884675029336055176402210321205916891368195336640278,383170293469302626177140858710095449991747571704698670,6228504911844926729390526175266032460884399096943885981489,6228780282137381445522970502033270752124913022263361017683,15543233669335453766391899146758143461365206659017390032337024467076620340265290241939,37487080986365644445603,20041358196073043108816498500769701,85080734133499023252970383310096471979,20122596786517113258000764537804720,680639844067660772995213827211660831627185,17688281688397229720928643323140018,307090476037699436668721075,31072213095810475641722980913696942395916421616997184591399559918963156246729271795803497080558119852343315597153988280358911]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9885050575363199708649618338331686060045494048831548234509438907944315454372847995029393424472225931525302158057587373526330608361555644299511559341398732561386716499440365361004291683752581274270195338475090597441569609394985458112863415046734963028937511009266488070433999871265819742016828138051863593304389721918164207167161381816593702803377890545527439626121991904358916000695625424701370781171779277000994725229458088735907645497878828481185419721084142622750233239208560844997710983106956069904864659506840951584185098802887545154912577868509015738352902274844295401653033886323715441513460069584875271250362379396141092587142481697612290493870613117111893518454392049286302176785162298756905504847050265837215251262134369484146629073212072913828487629571149123703792475402898995775421993633019618456447783938143917924917191752369500418435051453562516780284007723272926843596353948676799685879447351985391846175264050559449179830544023699839427268404269634247250846544577890698684266433685886744574362669213101887373353995750323872598382957444272877129282258209129711932886999870361401648521545723129644202113042286894304317828117862105803279881334978034438306837309455106947005428737036774714791378948128981964733547002897789229003304151360492009947784537615544765215593195628760651155638534686823091941265279605800687868362101556257840837712727622158105821450433640579510676098721996235881845597666022534640484857877890241771875962994805820508260530918693338581978906351873689045142811431457090389462246527927251110211900763816073510072596736987655103289990309748842647030147157159023967018151730677936040907815324936969319971540788715655536781201502087302288554812552790989770600847365078794743444107813738504778201784718411934696405919723257052054711011291243097059844808336058160561535910369895249996132755862404296473364036073050926163613732904540805053017195418731017708027349574347610853554378443474792087893065409385023999904162069681645037449675061977086161358849302308408797940653281661840003252241322784573331222268787506230303044597071936281339402505805585180988735108643289447264918300447341894796825441030973986987610405554614543749852956288804293571072118027435002210825649183391752827789811276325876557274814068839715095083315744233742792831511497842545914492184667897372357057930783271901147747549809679741503024155267120691798994607465860546557395890146901755523139233422198549938951397014534464045297128169336712068865634466552984147512860014668657602075307787965015428151252080805429673607277711008995963550288968532802868910119530431736736701871596953004215292152334683224634880186184400186154105106730577654143986373402547161647628610245896807506999826474225604794344775989949102192478280399250051000070194171313537969317187852721804428126261329882172272191504992166943642801465403840680016)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [18662085007506623930341372650002509,24096770406033785638477357816879189,170161630585710501911094837106392897631,8544974933166325889178006973004860286135433864172850853444825577161801806039629825900685969791125,127330048876499025362280963449343527267175213057653701605562047754860012064294601910851785,5621566885668755843756285179962342469040929542932641754926203683510497,696978714185903634628921937929201616296223,718440596975930823960898843005339663267247151849445664,20122378881261805460403184486062374,20771574470294229302108401752348969,682521274089744608352207861758344638988058292668111148,36454369571811616823598,34831632655242214119728,70000434652498541684146228599395978395325640001729024747917116453759931012348388297646296170905934181,46773717464514481870864056954678517897794464258407,76332696027358731559641257202510552594109107528916596548770152,8544974933166325889178006420824692874624886782933654455432477483296966488856959442257712042154422,38483072510544388052554918716573529647469305301680379799759414743362704054536796458226776285911144999907098565077,573443560673268053478772152649070287231512283739796126592469087162119054284141362783334877810972003604965,21156353382740194874393955047815021764588387729847834066065619938335102037468201416170675175253226138774789383916116291918326,231612230542180632016384658855291645405357439984403683094114549609739968092671]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2992643915504409489153405944048147096392403605214810965844547578464608292015064194031510348883826334983451324151275260352515642899715714621773144781724607895923739950677551205709584055374793105824729660817343507138254381753242261506705015887847509128950970893602821294167470563432422735896811488043372267284955723239618142525440742766279786646587741936216798371088013560619777089484025438817714149858344242154559609037874258032424326471830073508356585116857943598139555327000243021403310238125060336161252796169881604367743962158403627042537599897306109196496466598906942221531567975475883979156886130439321026862992730737819705762968637334589118801102450039777667042811003345573555725039197899719387165716577630787805155648362768543716092639009824208291130117553296298838793224885064176771776372020512329130167048550227250894883024108448460429919361995425450166963548034585609965277869921281750864638855954292815525634094571456559699406728471561664775852726418460151392685599506432258466195679539943391052846951474101043146160842004103676847155820420518553497149462833888636647804424156318017304112500775822351922122654276074635994871129434524685723377041615352989271674903841442265880534767382021103010669778318349958125236448450990366956796618171556170309228969923809120770561841217209758133987822617173078157156750840335800009545061398646838688375804654987430669706216528163069253389855088879274654046026650096513381683279391869057691752024418634569856060184643147030752815138109568801601910890519111460717489518803577660677214018337319904558938068311256996067855833774106401290237582718816236472314715979219645443194611868780467328411707165873791736117133622461597249085780037594954581869959055217409259903662045522806820505480928538394334180962179387866801396617848574000530330163585534876705467309233339308622955683687128141921372795140301739735867530693922327340425968599565554415354764905036628141209202608861741760729913110967379683360991958942732530162615313891322235621426871503611246103257319902337031839037683645040177318949741529766295581189533420815139396396326331076657156527471461862317542208539686183768240245083086616775091886232098089860542634807405694465327758029052385327243799001033485140601339863094178526658065174391816642982140971714018917286903977481493324449780004071818402240630016115402530742929711062875476722584415687704568747868320620953986590553049173681585021585236784435368125321207772197616325533893451837093118588905805583766349863296810093209049704553344113264604734809489351445968511323946589363592519430408914553827723605925352364651267640436301628362156369652858826496933065424031555338024936499856144097922297313190251614098684967353386769532404221485973252763614592551622746168928612663935005729761732206207745943657544952633040353778747203781633968721421051119407086481428033931876051825045922790739895455626781803084)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [277154422952952319775224271699652516410,230931840732585301810027071,297428959638095568348846658,696982703574217583366856150860193460918851,25962752021863400093072131648690756,2525696319651199043300875246149,46773628212527706754082531005969578700744889145927,29518339723916216670792,249913362330033684449547792764007029474,35569592465992276482788,555397985947615214664174516283795818289893,85080409585228759254296400410623384343,295010370201167567220513572,309522645467170511610944301,309522645467163914541177646,25962752060549764262578406019341103,25962752060549764262578405214034736,516713542176878468666013457419403722997683510306693115406431951677,276876482834883922386099008,696981374102832883206426034821534257519425,696981374102832883207163850541287111138115,696978715322273238481558189741706977778501,309522645683378491520424774,15543218856994509338808465373865386846005583786840166029477421394900097911605567626056,10225193418219527299371861103900852836386578946086748232540,2228552017806835285577062619997,4120019202840044132796371835742,3060342529211758617482721499999,286549217611329494784154464,290167581445112009000786785,25385314167316786223971,1383061748195031580614631116471180713728869,1862070986719092325309359889255,15543218856994509338808465373865386846005583786840166029477421394900097911605567626088,696981374102783355926363648201103472466793,85080734133492979066594167933251492721,2347417236925233486819221805938,170161792617184608397706758685618314101,19959772940112653781115855713049462,2416720116099134423836301368183,2139403405589468602703200557944,3060342538067312797528396536697,85080734113695610434880810926969330555,276876482852898333780482940,24015403004543931401038843736169341,461828554846816746537982847,3060338901991577922423774583681,3050424501049752422387882269570,297428516916237797708995459,10142403264401336522611082166311812,35421784130496021437318,305895130084535885419649928,25962752060549764298607203038567305,3050424501049698372593137064843,168167626213903181131345639724951935886,4050661917871631396599383661456,3050424501049698372587767831441,18243686561005654557808087485114705637470837654,388084079850297963568536471,3773395991840137655824617053080,24989077562165678022353925388409753,37193104124837518547867,10142403264407387126731452154420124,3763488853161210035830299433886,278086146560158352881687455,170159845505865075983268487661552343968,24340010752750362402902629859859362,74445774203715787254945616538280205219,4327282089772413536474130110647077138121460557721512021107897733946281,32617663014660034665386,308313128739115228325682091,2535607095586705468456820972460,67798741600669224645452894423341996974,2317695794468335308743493229488,170161711596501843242270540642640174001,3723877189608053051911195859891,2227012519653604516969650643044061765901236,10142413177601617588666006243122104,36602664199287515421626,85080895838114635599865756829499792316,374183153098463745821511475211967241250153042697919424,80427462424200768616662332784906345410,1393961417436008766705761641601685162564547,3109856504005751019983640271812,37634781048553328581573,3050435381382074904257051630534,3783433712218764044866279119815,3050464403865959064571037162440,3060335274918953139165031373769,195868859370638004831001547,2535607095586705494856106384332,44214974365898902536844484252674918008472383724494,5709649621959030277442704766348045897815595984,2416735833167915194939288624081,20528215254729396253992505972136914,44214974365894249751705042562472903095274088569813,2535609513438380717724418382806,1747775317402065267490605270938613531843549,4120019202840080170391631829982,3050406367162404153156858977247,24015403015424706445376282373135328,3050387024349290319090063023073,2535609512847994848568916417506,3050387024349290319090063154148,4129890081419255752868895300581,28558890586300848794977315641629670,302264220284781517201021927,2505877188731221003691586100201,327633951208138468296432618,2515800053039407760213662440428,25962742176372263129407868882033646,37487819466748268157936,362686601186334227162307570,36602754042585672195060,85080490189924980418096507144166087669,2337443590648406740186889231350,152879475258753329647483446321515535352,36158464879360094444538,36159653829664943250428,204721719982592190353933192301741644797,2159163296044854216528240974847]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11269673626710039004981348644474105979186573199141911711988790192784806636771130494299408280058331380216690792453260788958076260482754748053934128835397795737712182875089084643434358158369539266688087251241217930977385282374727605436104492098937286207975785760788856460145102383775126910834542203144600045290426031366311721966958755473339312830718889045067661134424392372076137392919818980762116487642778665227217419079981895224374611665097831780951396441708579147368075618548508594696801601348753641699998575471698433047586883139212445921354414198379109552498097565030287693364791317805106064434241471952896248925477728482129633732012479756319864421330154261249750409975549305133592094229299497650201659755156607109640705888728905226187324821625006438148751218126343077605472791978252339306596598725892452774920180121570220220116285374838629283153873462435630770550347679214416364996544607402437356769335835838091812682386998938871970543806667953495050431753371373991887563768203584930675131957934823334323571600089260303327987062314020961030557136137941970646839813469168691316567147681262456220881900603760393798864346046002777672234664822957680006891926675151185775454823808844261863153516638688641505904253904697236020567150065297279504510206222360326572086334491021556056707164493381194189469573916269216664381009695024276970550305930036261435092224317579122673238034947048603318480733656915068592708319035180336913732769224065394103062332916511198780775220145596378609274674225687722256315996640972225540645440522895990650909138000695619076717756519560960373694955840508212749054186318182402371833819108173753031179402355516461241489708532942119006795327339477243489776932754935157546739638183652566925455999136188481851574535703807204073792238006659290275670593614590125354385340240322839575205735296920499089388443402409630741043803487314868251094313592561731796655277644282303199962955272691524811008792138000706639294279783437944735914312139777886386031707952692670732762017743653183007274189838193635892316365001476289924636147124473343372456193846260624135186944281758287859708822855587656096244217908662024682519538066603092257261047396792767783873352578301966892560390811288056367289040911256801348375636857964964063999369970940869650293255265936092882937922786682459899084997363035896633313563190217514752247654624371318084270768581758522740158555570587358473247490940892647127807258638366860458368064989198878821352189077444399550801537864113247862284298046570205863225009856528303610831456835115923107911706640200463500650642902060076319019498830884145999676666006121772968555933399220661593803392231166289735787907656282593424855788019762880974312767206420804624571861881593966104127574494004687218679063895915255406508775680569177497725832874975067335821303601084350647953388806727411796555354809878711759543052301055058379915834230859188579393048579556141474477381811293552719106937143051199838411527847239908942654911979112503950516603868339028830568244167863909826411160158072722686796592824962459309418578935322365542800528044476580104753528666380822110291457792609726519510971320226706080627967621594021591801701646509699375187175718652579697856036869596732539936915914824362815982229730881357716614242646960576474306882618668694476644942224)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [74445774203715786664649797383481400324,383170293290662524400346080925110632539191517112376348,2505882018383210803498817297437,33797732162838648167458,357850307612056555664677924,3723878398533872664338930375719,37783490022612004641834,2515785545929374127323915164716,459410703171492704633396270,305893801954967166497823792,2515780709045504048089805036605,25962752021863400147132925269548094,3723878398533818623342425709727,231612230515166374457771570492873721482584679747748823895741006856299014462812,307100807313237028031864157,3723878398533602450560311926110,33832128924828120125821589575048544,24988770503469386293974805406063970,34536358631675202608484,28189921964418323651941,3723878398533818590357076352359,3644784427818549221708359277930,5575845161403293275908102450942037030537993595,50624630054899101700423089632304900692794685006370792253726140,3109912127876189892110710283709,85080734083975374691255843334925360574,36602663981589582618048,30506001937269170547213320898518465,299840317068524611945897410,307093871986212386994331076,3882326258719940343936451812806,299846662153929443692813768,37488324131594596031948,20609384513268855931935374398496206,307098446184188333862723024,3549205980934086097,3927605124642086354,34388874742280369970644,291386101481408728894676437,37340443892473248226774,305893211515041618639330775,2446390774370756483965934050777,35569556421802632584666,195867531151017104168328667,2436557383562918052652147776988,276876482798848542256012765,2446454857919072614327238467038,276871021877967608932834783,1238086335986419210539542814176,2535609513881102575493447622113,309522645521233511772429794,459410703171527889005485541,302264662988605082016062950,454574999820965605759786471,10385831803403870950976639739403752,1267801730861713414372449492457,10142403264408715382376749642063338,3050430545678850495533756325355,20771713115949785572316667820842479,84416120135592052156078983861213896176,85080734133484513781933751926667386353,10304702164991478743359784409112050,33832327020622881016240913838644723,1897365583129212565772517745818208770652713135446727888225185298517136794945789428,10385831800987052239343518724791797,9087618921352024811390322480586230,85080409585220290722954977637754510839,249923746626636680276808656936198348280,696978714916565619247322701264044680158713,83086648750910034172654521025814076922,84416120135610193864954839932163857915,80427868191265308566993721445680717308,85080734143412215417198796830121139709,169496691514600756586147933799960255998,1747775317402065271117677877687680408788479]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4696717559472776625081348389769921644759756237821922310820721553967734073467383889304149072723937687017015258339311590845264912716349125163687649618442443758807631792278954892177080479925665689463428239398732168539166546081548760471389924739191546825596522460215236073121002800004559043136208941898963521343027423800199178491131514347980566364432619941186896583279217743016650819586669423978076944184330851355883977531464489805965778737602359045346423669721828937933247088997471277294001929048418428818263010451154646345687912960697092388812999674538415624781345095317567953056308487289673795982219647214603817573613660829454731813020304269653455155071363497312996279896360555027966895055318521918157872531433817964765341687740178882696496222386442645882559345010355466279478715743073468874311696827650420966535058105729781210485953443699592696992030109518225978830439474800902138118587353225305111343539562686487273240257519251820874939698475602870863510152255202300295168608532628831041225901719330672411148897930974611957143366217016050663478288815948637242143076638221495175642315878616597507105470563085404562154455975427304166103221172777888014931970712266832676389161421274500391423064022914553309892301617729649208202547849038229338142892866593582999564716203626137196417372096893941529857778814506029392114125541212370502762254950552220459089510351709854370047903701213137996356255944779574451544424889838823299789427935666253496579416688375543597075376686716223717031708262495922150837733236653759387021965418258183719481986007143880272600197445665489194565984747130171215706758457885259562844458847726821420703528965016102932981094206200217639822957050443882714492385851505262010585526471913334028142984462324267413929324442011617806200616244226040948656155183980030787944173982422333901834583627082413293189251713263417677484930202257637211440108442139199566630701562547603101501173537442149808592670639358024839320348288879565951117427748629598293692218686718381264963839629169341176886791435075162646156665829114441580997500042837504664993132092815672531538166978266277395375771065103743847739749250018319422194065491831650419603624087782040963309728660890228086759131348019871865015248903396209784474425926772181321508013545108072295431910325836354915707561921520076100645995930633413116131621955947307393589479369161784079224515712013686422468971525366926672208229721696949501783810949457806849025671996763912984549446683932706290198300519433800438446870550830067925250451935461361901539770938699867600031866317996749103537925209142919204683036705931893828909928403959912505672466660185446294368954055387436862338956612099673269484798367765057734669194931650876801450392177936155708774618848059899840245587386581641551202468041406647136669243637649607751560736557459092447619029307718432296540088645660935251329263811275753755540231236234919193669499446360929193962274819488107896118610545052128189618189887976376901227375834335411037306737191221776673529521714514915506648364753995732007923515695686045105467637162845541761912153604173771376028706773693917477118739309039054889261089576592565628326)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [59819560017913150879960194246011723266,10170294133399294109292869080947827729677721091,5575817938813371564616359048522071755047771652,1137445807864647083870656279453923267145172274601893381,1248192555934793988723529972610682611881254232887860742,63075383566513484944581720876392056029989186905497731722255879,2476152119350389041610709868040,9317956058758073430759218042018397655946250032988809207317,5709453598047630196519314090189965456724237846,5709671416650406791040807536877809832194743832,1328619227943643265179555042191337421217308,2535607095586705494857716997661,696978714916070380360382073191302124805663,308312981777799533271424544,85080896392752877563080789304779513381,2535609513881102575485661978150,84415146312492507355898273542662561321,11330128960806813820256470985088953085494337068,37488107697126567353904,37488324114002409987637,3109858921414614328486222700086,37191734672094975073847,37488252056408372059704,461847149182795861154799162,3109912127876279968501304204860,276877515834509061624372797,35420847241015636303422,10304702164991035156725125017771584,37340732067853147479622,307102580236699806737079879,2505874764828293120124231491145,168165922333009920608984598455236664907,139587679539010991618061380283449617961382667722316,430393531643407235837730382,305895277099855183650233936,305894244640800547561446994,19797890041790804217986280237178453,25962752021863695295038106232692310,17850550900179861893186884204633690,379621450422038109479050845,307102578525087812459994719,80390975988276670066457851955124010836098901417575,35130401162714250326662263813971560,17201266186720526109506817352965737,19148912353176656261492264768347755,162184477422205975480490000767195979374,34388640445148583927407,2079954478262417324638456094320,2525695107773648283055474548337,309522645611314299606605426,37340209683300512243316,2505855422014891020492617424510,696982703249619783404944207696114732048002,2535609513438380704520614157955,2505855422014873001692840205956,305892768648965311202565766,299849025319003227543576199,308308849382854663074553481,309522645611292308568743562,2436525943521749829174854393483,2505885649293406934004113481356,305892916078840100493893262,309522350283243135798517391,85080409416844729344488270072202436242,17363723554511601188118988601892501,631635859755516942799583328910709858901654,383169560621908991149091840032848311675872798493056664,1862070986719092312114951921305,3050424501787622185336264335003,20771693310119853244839845563965084,305893211316784282212998814,2505873560772918304522170801824,16771401888260292465008200579203912894803910311,682521274089744609681354678340092832557003278161813160,32322569069099636367017,37488252021223999970990,2387033729982662174168150744752,11151684884939399669579480417872236799989358261,36602538098514863562423,22433835080338885353145,35421784130494945861307,2047303563141056075351601885639641086566078,307103760629918017554521792,275666374063410497268653761,275668145167014355499392706,290175847388020042164215492,307100806844889060970700485,92816416381565961351031434622148400364758978830024,305892768648934521117351625,308312981777786339131891402,308310915688318925056417484,51428270701567782136247255711488141209087616705565603697008346,160191122404448840477079314320279084771,291385954105731089848114918,2139381647728746745968543932136,20527908196026019966970600576491241,3050356800613450073411470663403,3050424501049698372592063323885,2505817944576991548189960871662,20528056748832210384516832245718771,309522350085040771729628917,2535607095586705494845100039926,85080734143383198392956350007671037687,146232605647891251157237260398805655289,309522350535453511024811784,4090301387604389527881102729047,85080896392756504340539633194451148652,309522350427382525747666800,309522645521213707139391404,3451281297096620909429901629219787421796529121795988607959011630096308,3723878398533368230394339827637,309522350535468914121023415,85080895838114635599865763428180500409,305895130102515090966093755,33131833745891802800596258040335874608194311137239225179262735870979317714,309522350535468915193946067,2535609513438002322946002362324,28272896440117972473295272275668209412332085484295527299481919097548414950,127329805627843412181958774094684397413384900766652148746633949682116219335888936817238015]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 28608040466658042418141998491695681091839984971302402045652102872620040460218000422951588937048927230320365813062035009678894407350617462451690565174720927996348431149701586715360524448755967746943335126935597450707970690887756108311078128058442602490410544591349163867214746277149767202288198471022599409119627069985010310519288603507654454832342540873493996699179792450354300291580934335095726967938492716109985975672932223905714725206890743159164703907558833703708729779745485307656125754689161738211728810340457651601240840379010715113817469378183549451652925940938286317953188468242151354843846703888433644009703492463229785568216587218350703515933824871457558769654752723152617696167922035901388987523353446116594826169295301874007254707231719643487201316121735212912719934898526583293201509322235328686245345301625528149531869638028011431474556760311062107633369069831086268628990105826441245797689693334382100008433776926524944940558731695513822370387366874057587747528905507486322048870444198156642551835683071891805398391358732978745944682721927869374250268810830559080044379576678161087882901628992356529597850656567391803899820930064917281914142163377734030386250785291947575309148069643602737114540860822171758386270534548923395464965850111780567473920864735362839618471790133662546087904113047219596272270040997954983259228721424019000968784154812724626840990320450676896497238251064768733840771824322143255881497990061871483659822303011896238238968804440916610065448829722427629366938197946537221978471156509478197942058052714049719392236532342038238052931021599176606498142670772420948703504610480555896599131131530255539882327288282790187788724903313431298819596041935909116813495317952470971321147149232545380867100389178218508320351456851176477177599580019705241460254402190575268633359630729800007536127898268292221663768733697994217950722517774917812084480337770409733052123377236159628221915498921687872356800306726973185132617204686022269892292705757281978858331276422930353581798412567823829123111339403702828070981003507059400164766234827972427917001259261479228684219203082002982613131244221136710205504303484979782354349175468650864685082181644038886265417552800939020015726238009268213374444004891265528677142869698466763929932793653191287710323193492347001163166829928668588118897355612305748981503915742907346327494247061084217346952885338957786922243851910413720322111920968124396528170818587297535979925122129298836595517684702661803453797140461547663438622375813860471879181252943224652690579130731197715294230625376943980144469521432078091642411415899679999678907114667651161123175911062598622602518872679124925352335141891505035754038180454329690279642569429562387822968716182224102761280067817615527707197481726895159031188951545121421278832536357009284843308790634927310395616436817065484708661327082302487081492885464051083184213000116271538142111154651118963596494593539274408111508240316612759460139755203460682602093995971226594215152852790430526420045566995617775825890181490406939138599466194256276592304900972239335252763277378217468862379622770042281192202404790908658058259305042645362465512690938969550667338501340718252892930030159026505843377214367090716709394738707562448666931051757845991039963306364896198943505541196558410343950543105480255947293068567236365513672514)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [421298986461989857108142261493217337522957863936732709533033799712,13783254489453086831756966835369917469020561458,1257898213499792219662293147700,459410260377623521054335030,309522350427345129734840376,2525699946428766116524559081538,2179001770811017847712174940227,286549217611329498006396997,164844150140446770134434710692234764362,166838235523039387763835508649670713420,2179039251643550627919248891981,2495970041049237317456345571407,2693850619857224027070871642193,25962752060549764298607201159258194,2505855422015125207673240854611,168167626213910435128985185269029707861,83315585216033277548993429352652483041401502703702,307093872184388361979371608,3050406367162404153156858847336,27389445893480060909144339426238488235380178401903787493740263501106290827,305895276541437417162711367,3437801323762922980910928693978067664709500434269493247899649499603273,3050406367162458202950262366541,307092986488422860904210766,3723878398533872686337485447504,2535609513881102575481635447121,1043085767703293232594606277383654583070914893531886511704943048634042151553788905230050664786,162184964348589262374589562671094473045,10884048715314406698591180168936839869469237592,1043085767703293232594606277383654583193514536801157620373610810806066886243288035004738838873,3783299521305122741461758976347,2198811232685460106325825200477,360275537912893099764523358,75109576449610175839352382375251353952,842214023359779519067496609293537534525013202040398986940637273697896610953958072135089775283331391431009,307088411101245885639860579,170161711596501837781764043656959893888,10527193208743018388245039242128516788468785547,85080896392761339305894278969364357520,2505890487653160537771072037315,26043881727983903277318524911264239,102809329023410585823669019689152531069947900639640265065834914433043855999553155369413016314848616948,231612120087265963422684001689660988623964026330807711020273879539224106967542,275656339322891165850968567,3723878398533530359980925166072,30505942506474107692912768907485689,168166490379148658994652508459454931451,34831578539474889777660,204721233759351578494580298132187554301,20365975789775333675084985464758783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 66295750108333524395343949972463209086656839510380926790291964565954619936163101676825590224452158617711695475293042606450088760266450823091145888752312598900476990430125051333882807365858249504417205019729851299061053071087658216563712892655768891005746768189699801797362831476169144943634202104538907544146103771034000649257155543331719320893767775050565933345648352554854948097312197299809687495101652109418680615728584176793304958193921650656364553104344214533571736602407935413750490116586149001479294594351329816984468805618878507305440726711394432216709316129664709438574300873835872074030495420096366745487997626733869927652664722070523360486750540821467722275200504112299693086771235731275816941929415190776063482021989066555830276767053403289473099088105670451518807326359607006755156323743129749860802278847295239782636591923851627084269549546586392124125890571869695201067663184449043016960725175472445596314882271511226747024684716007045561002850097808908263080516906535338559925661829093633172981576012369071771050802399208489126903026823540697756959342853033615948388934756205149298431197677745676769933556295056335216669145503268598059674981222671087562784227803165523072955937301893515627787192532839091793497185637244620979687656013148775678563990733447779916309101989417435681559501118913229015627428067083665052576186543200612752231207267103273497290404471031481884936782115147639702083852844148685443893498040281123419624337938718637311707849819419006556035319190560580478592963759498643187654061557709336601475033410144708392505081084186467722957187159935927734843481209901145397222065939958388636459815150563796435185224229995604697968798066754485154854841643590860561973106171452374261577231758761803331516811440759578070537315017750191885521724229090262613192768628104117938117588559211555691846376949670663814213648602916677011546257324809288224267275033216363750939661505870867005205098399473647163003422690225573252566878575899377538037286103118255276273532603040205135332852606986333911446954802080213079984470228162744577380955549461847902842074522178122037058510042243916649275741510940381570711632445464442578773963795260673511915932427148884651150133259654067247204612124081964645518129360286428103015458145292486548857445151172586415255673138308169269832509046646912064074212017543899320440900987245091403401831355354993748304959177608978403557519597156366152051900507626763191924045043004817678565058780033954937385859159029391440807183117043201852227402005511716067624407431898213379670043230486300623252531947940514805443610895777284905264097504524347967759004783080790463679667224655570556942747968924190497570344922918081747607528074836608390528642851670371248874103844111632279290877691408534031501007464683180229949911646113540473368891298391844494335921435640907553056499051533278061491867222242078642588530659397980226429776410906745220440209343187905769818814205906006279163069156063136086149958548858086256442736070355878079175139216692075552998330705618088228479938961585172396630089674812754123738432469903935908933750755165)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2486065310627984652941138567680,270820635972375055114215940,1043085767703293232594606277383654582972898042121734418753712188829223040654178198942289895944,2912634240064169548021127902509517150945028260412565135174906588093615843045417481,2971919789753675440077996246833965359765902492561373103963108871105667365421064714,3001562564598428386106430418996189464176339608635777088357210012611693126608888331,3023794645731993095627756048117857542484390691529099226806120357487992239903678988,2934866321197734257542453531631185229253079343305887273623816932969914956340208141,2971919789753675440077996246833965359766125738398892254116443359852447157824987662,2912634240064169548021127902509517150945251506250084285328241076840395635449340432,3031205339443181332134864591158413568586776724710181072751311154117718887796711953,2942277014908922494049562074671741255355465376486969119569007729599641604233241106,463012055880042633749184813248849071991475532381664527321599860287644193004227370780111047981611514350830613875008019,13918333616689883048837657910538371651291857186400246113037135975099976616191355822128633894609428,47201009384097696566820577765481057158707375828189490913197372799135899153339653153975611302799871062296685060629,15543189163555104026118014415855028980030807981034905685375053152093393774767002296854,24770925737836487439382577546181488988032976098568440226458827898964774516119560987159,203423903777052367725644098751137081593491340729166963937424682762589590340941364217455128,1043085767703293232594606277383654583070989729358742726406940568138124725942455711053480337945,3031205339443181332134864591158413568586972731341454939301326582476405590620054042,203423903777052367725644098751137081593491340729362969903922292132438274341509056180724252,573442465178713275582970263981964912746272613413210980484455391077956452322054443164304155815417452044829,4697640674744019153575692402540256565659230941750973063168611056963286590804100004460461122024814151142089248,127329805627843412181958774094684397365499532199213576717887932521574184099239420060705313,1043085767703293232594606277383654583071025651607932768363769764682909600519947548331864171042,127329805627843412181958774094684397413395864526713598063632064784622599375841967630131747,8544958609025378161415014624326898348334491668507190219904711249383099892148615920927693288448548,127329805627843412181958774094684397404414205857722731268804115282527294829304864814866981,1043085767703293232594606277383654583610532920180408850942999133326215401574590480092194087462,35420342837857370808875,302264220284781502168408620,2436487257009934314915255263998,56377825827973983314755,299840317266700586930938728,24015492194255641885658020816921449,9817805463238320359483404221981551,28272963877840083425620605674784426556041223427285305795792136351333163987,8544958609025378161415014624326898347531267797769362842888395074394705037067877854804959807284180,85080896392745624008163101531878466520,2109703727635435256167126377434,1043085767703293232594606277383654583438824581050326083539338451650524159187579247754041566171,25962752079892577376419072032875484,32765309057824266593246,253900693147267739824006111,2179001770811053883106263671776,31732093114755835896801,2525695107626038182919912760291,4040782583748739252703300101093,213351479115639299944514897552012354539,309522645683327902709425132,2535609513881012426525422101485,1682441102953482770619957652218176937108469,309522645737393088470426614,2535592584787124941610959250423,211585485429524904333026296,309522350427382523064329210,156867484299503818540574777714323694587,7706997563750000058531425704824305658610983376808268566373000040453735117012543500485321607463338181082162175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4178980756365532933649777457296567685311768920298646619157874149838792796107308905665400220144864093687765320045155635184959256153810649277236125733803094877630874835736907206349915497357951889453360481088004343726092176455733035230479969951528898414537602823645777482055787821101363235248418933041219552353443038232580874325411670419062390690377927617895964445493849944764399089531031904149065622628085875562566266393192057183282821519863047071513765180419638784220458770987131451499219128584655891519125509952882406504382904397161066801426673839736311463775859215458186670870341118716388027693751069233178022536240330535155443182175219757490968858753466353883870950018383014633007164503825637080339026411459473109735624234094444861487869438432266088734411310333869377506783160805204152179637331897373917339661722611030887274595086056595036859852447660535929923748692468283227583982534358829242247621946093704558413855744325434311594928717540391902357739873841624213801436500017477630911986820007475395030838780262360689346628052405554125279338495212267867201012163483557069094884166538275208351942833405801262880397733725668577011524564487055834743580422256769878866079608432071057629792516875941815755354888664585353377450916504790926647505117243700147485631397033918666619904888809024113684175525603933546599481242949019284498001729059752152336117438248347162907768473556844622408424852574007338020332842034896402807409242046691296543330039710143914269795105004251493816946841334715025014168932964064574307427440011976442159574530849746862999251361365637614150713841578716374157752691583138109590906995790878045463712692386946638172052318225364821021437505685994211647692013025435024785189948583717664130522509959829283589088654355496061860359897345194563447378506005045098322750513967680165567746916751179907823450833397320641271970275200270885390178897970519802795659427665364183274676502382962964924773511032621642986658974109610478626814240738809841794676293339494681919711334595224824366668087213381074816053877352594327786650381357619271386222350243998256591451707363241718692962255276325192919392299034735821129584315393882145087103680484432207282329179434813613365686761855177513347976575931348230624057332575818847941441946495066033052921868519510631171517073596394151986086281942890124888745957099598468058544302093616282595006112143967924597544492576316241457271603453841120197119853288399296582462635914215238642086840576417028801653731038938937939769938737539113231248177856520984983740178559882848938243811867829801117061815503776528950380836160473245342912827153210129321123242090564746502722117349514790397540028806115886058008581644481520414091350510934651414167344916503890596605919787219498972418970714673851148275538418811239111246355325884687469217474511351301945683515844488815393144652545028629460649521889904518617849996324967983812214366243189816734929599300695215244838210796946510912643963916790725376957228858210466532001040902604800591038940260470989717288410139955115311438457382733227156771928749958419538812784089093487216609313592714236219947034289652244)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [127329805627843412181958774094684397404414205857788065483252935467512262753931764311467048,5575817906910601542046142820508365289637422121,19148862829525880325101316892435513,268409573870074366037435450,308310915688428876219196475,19392321024681940533988732948587580,302264663042668083249226813,11062476454302542833184014027197299820376400967,10385831759876343176705040727319626,29856974723800044570495393638949963,1043085767703293232594606277383654582531476463147093633559481013662525401573680064428540830797,85080734054256347578266549797810119762,24770925737836487439382577546181488988032976153016278931263681762377471539314133247059,615299647443525319996192575471843457672278,297428959638095574791595096,127329805627843412181958774094684397404414205857809843554735875529173918728807397477000303,2337507670653596706383847400564,37635645818847963882620,8544958609025378161415014624326898347531267857636855037365826903685407253451782521871929023079557,70000434652499536452302676001370026997309959877662505859267468440413821837666423613573454306355389660,3167606119420136081616029065665092159439897461836569511914931759844926512876180600679180255086741563544859689445172127077,15543241089075864352526493697488904182771976640325466738414254602919924729624637941137,257880373337925898881779911219030533522,37193103907133142902164,76335050129092905799021268676651412550651851299368139967309207,249905248999743834723386210940760401305,23909772872392334517659,1043089252608896967216532410188634554811065472012233493988069282586787001037313477740055176665,419654286746818757798062235687433862237917693996326533743472944607,3833421227342688863326057681695087922800940938042688029838033719714001610825305020201513665579959564345854366642779497983]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2783543322461189190219343971949891630667191066161786692585730529205594768444031681935660999735770627931828534055107257687221611182273451204110447639518916688650013472799598414460507205729469210670455973536958055930611582714432776680731310642872649051232863222038690616300705656244614277233599233198327939288397940285280478553649520395788872980366445616228879257108473016071807514458781634500824975113119095739084609512485585967546590727258707214279776411008546292008177414848278351649575242782333722843515873400175006589979576263029020555169943973836573357397891804186645131456511165626384205981105501572513882468701278984507128997382205032748852746457121400780027411469276734957853298126755627696754878201094699334715345606775893581915648016874731561909847645460958985501128445689074502249377824011173433299320614602630594975967979947374806096641393593289124088376326842145722990386010962291220230496083582740772499516719907164265844850282057302959094818373925974715444131114618165012788468096772823553147295085410432433151163746961068619146422818357750932313118803278330881096238897872278407536156487458138572126674082539360085871970786475772186399936908908193788599250787206439132497249507349985039040942063019789049628463877803041558969825175842424671057438166679648631163946934931636458408935156572466494554612985082318192343396209024062160414561772068113144568941199026841722067755659562765216575345238518394167589074695935411636954382668340331050734448435531818446947258690992452453961128173643986998191227490322314669711242152204245309833254080796868696085524105644224589055241240965391648459556014918487709221904712270397561952864807002432119117293263038597183611896846555406854636907476246046865067326708898306808177767269555232357894204538408666953548300175799670863396909931964407592173248020875206458715004120447104445627001247528200153310239931704296095105672919356414401212369135117812470576356682145345033201662461901168976028210846132500729025949187704887463160349192142394503771638006494200687673140874281348285519094170815346275660910209300697450419250185536238058060925837208096342508127178285084325195174749355403514216578340739980569949330950146974342461592624097016003815618575395561767192864534607201719199767911757891952245893434581911948286426346905496903995308011215304613699618671674434778591094388175590121885112576498440050976342648064327426344971309519103536419647393384854790394041829507982284312593250177694918310366196656646215255612077495833760331307017647734695416672387085367741760293170057120806175095499630042358376238951438705263496819445587751329592999023010082363636335926117428722981026687365384916003597339062544175348230901719208228046679391245599979936694169346371768415126831339531133834205095391531981737730043376481016774463883866669843464791838919643012472811699618036979210373954904979904911634873950210659446024659167189395436244121493409805770930767387173899995884)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33059303885337755952681,24096770406034376672878052190070373,127329805627843412181958774094684397299633305062282588374253213900018931108855811565299316,19148892559435687901028250472883835,1604560114849031545743883839107,15543233678376851976042119874457132097683991080287893180471776493168732974210062689924,67798417171256920748978227516539086551,231611567839718433508978447728696979836976313897638078316920696518543103960861,30992789678531565876379096182630191,15543189163555104026118014415855028980761960022547164751187757042618466096057011087152,84416120086030929107583693624746059569,24989077542823602832332600378173234,307089590593983898610050867,33059159596418252711732,275657519067782373536704309,15543189163555104026118014415855028980761960022547164751187757042028116218310031517496,31436548886215157983034,2337507670653596726175056701243,1699015334068589239360065662907516070714338035449248793095353512585446364281063272014856529724,252573441568105699873661650736127027006,19554580365589978441675992270579519,3179181146205678265588346136385,164841553952394958687476948480529540934,842214023359779519067496609293537534525013202843990623680640798047766230431374122721588790202642985068371,1043085767703293232594606277383654583438833559419947335393191030752195782530973563383154091860,51227182793620308176850332005847188113607269526033287841261397,170161873954822338079237654625617684324,76533563285883895321944695128009082426757829631265377486055285,84217697862754984466502750758652749464444554283683540559643117935981034894907709347835259959537510266,84217697862754984466502750758652749464445357581054192836901996551991157348796037803408232617506711421,842228240756717138154064800244493701323203152920705335949342199748513359276187775546728247513905182746496,842214023359779519067496609293537534525013202040448062711790091682974212807525197574367287695385628387204,83082023777144995233395787315955771270,282920816586781352431658888,299839431570735084245362569,1897361958441785159438234304255502167879760267090031943772528451385347908832274319,156867484299476012951575731665906116499,1043085767703293232594606277383654583610538923666257552650913502204024655779542009323084261268,70000501402092418837612653809351353500072869735478983084905439428706653336872431044370220172851292096,4697640674744019153575692402540257472272927671529367675651257760345071668603439073428397039667383354763519966,70000300925135897898311799802485951274496285595028255934937675586500380681762662938427293704104388575,10527198669876482429763286137088367137525016544,267796595807241484030043158039810176202416719052072128826656400059062400886758,1043085767703293232594606277383654583610538923666302203141971562334630442689984012444041684978,8544958624939964597200421724095403607621386699901098943526011826484042954885262661087675080812532,315253330061423592616666239865179885278287378512161671867681344400084401714849021222250571679800925239203325956368383]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 237504323856316416443299010770414334321483659807394862529796886388459572624709246169706396153047909692455725261722584259458678236897017902106382560214247759843430491267655529010011793645864773989808480183698368675423411966856418135659854163222847989250631446537656734043776806600054985440417415987717785201790599889703658928908388822593559227087331407368854980978215867739002476229484989104966896745084522930674002917454352785217777949275181168349256013922425729250127860987575237748872724674019236427404934550864021088991424474018010468335495390600313447922012700129618240953037196816076281331562759595022336098063548951894183424352264870097783042349846381087487135180450846989020959940206814484717910488407616713909402179170082754604806057239921323269247947885423708237516354068993628179145191039861014963490482216983711924947284196434102363904797403305885432389529963456392333863092261580771336363249796957503001457259319572031596870440581300258244749401726822147510361900454660378500656818569096450907798338999979042336668626819698342357756102708669638699810152170013560954633822240363510691372815433375881717899347834601961704804925391986116694189412667810739384627768301343601857719842105049491811134482768244361155276676985767893915076765663749087794251331264523218259564809084010902181454320061876009411385767239079677204268274421886349289602666712180893703933422837151912104687929790006244582510339332073714340701190761687042465405583132815361335919364885283049185629337697781180986494156745250254224811518267629019765699567257730630213735823122029255696866755802563422934297490601728291222162406371619657961252387825886886837963848093325911571705762436788740253594265798619980394385010393328066710412958681783499548419117901158922652201784518376893772160032471751867763405694358851710499057390178909332791331956135268424974316434095715979666355347871395749324974942512624563116859836799469730443002171749108444020964200070274261403336930984069284336762064164006208897144642652885763696809299803635843485212325893738472612634723736229182678642690008612710281880717698039315177959857690916534615562329407983276512327037136295686876845340318243417651084680178573430239886027319646952977559585598189711918363224604424748161985293516253715681743869095555929314688919555830764972681143766162579537410152336688874967628273938001859861522702058740404951131130716280987388459563152139601131409066498956592402248837099673764712239045644036967166280946950699665713131836548541396967129615772502676865352953497555395143540506429865481683598864430060696262495316762963766817136912480196291578230588904247685241099852764878896549428772407148974366572257749172148338295601267037591213418637779444659304720544221260624558924055438064261762787193909005225211419312622901585413539654304980270605902108479429266145874178947045594171966517375342242093787397832835602514373934523243803778441510241044001072896646013164964077700964043679636650139760454401604345687495106904582093192340347626123793778764558482016720)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [18256278296236598025810060658616418,8544958609025378161415014624326898348937387722148142879712719644642609558173271409831646662437082,15543233678381710859398382292787664416289995517081394234408437160502133121468081318135,42074987056845207370935231154676432634419379441630484722668739165709871355,70000301145162144691874514266664855642144069991794687604120216646254527227795001735629416479129872895]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 816008827032636886582647777021423871257915788632734647805361199079063835827169634308115143835828118669640061878933924074182890896728055547614476136352882729272760150121285419013461347206816831379259910124520218179396785865331288730704026808412348138914387601954121666812584305121082393490504619586703087224964895871610144728752063830021075542709673783326314960314529800929563515116864137820357160943130445065058030667433600303073264800002977657884348422759151130459509671175470100661275318697397699653486914807888933408752938008016246545470171438155515934852372182496212455783988570596884564493598074846741428981414625116054305539343787439029395836643470247635884298653444918349089170796634786645744966287888621419332628118386425180979297190963850136810881115984639167538982301077500724737149365417501877791844345043904359769763452051378668337799314452444555088387365858681501875755457600507343031159966099856963714272477364767715838286823775305935370348846241962638104550484321266217099300400873162210119897888834947136578143049163233219580747544272758179598394961912341177378423003031104326792805629482290211306387475301872383897899333323665501495363482558658880540274996025189101899640709302859061863076127209870626759515817912115013206519991267691898732485217097796862654768579021103362408713495498278426200459749199960453598046662641658720429523723685296867897843403006938969704941307659131946019549853473291874333107664057005657097729606515990858336749716653071453085939027169512146813498311006966787616299436362508823773554351835043048639073402205421798252844264031907247547488138250415281056535162145325434901208119529182276635155025581768822134730234768082667214733080546482915919893286291643414337955060516822826701402190770130586852510212229861895478300526811666833080830006581161806455616879745884813644996696789953530561329874878480450159630833208341055302736623311926874637119806028499863676577707294302364465899330311404622487214890413277569203605091727261632866770582801096129621635493436732051853075596870355521759375000800316057646144532577117372731313238269544942838601084470702803075414451347220898700657783313432126130850514385725983029994630243969220626137211664284277514474552857633541892727771357301417281766061563362792491712501769805921498079344946033499033685060107275996467377394182868648124634373287122035363004279071199144773897080749120077235401259675306969171970132504478358756817084938574190907787607295478840637074954875207203824795051767725260581286434234662674323232386207914344501263461267228791052666315192384053180994495748658116607226028412374644164038192446712533023719738497683642960902451221312853469914681739548831259809381288555545821267053357582109938563421562147708824710275204508851477206750779446435311193225620568526259571621104304)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1897367392822453464766003074709647241350151397913793769265377040728422058539559563,102811064545497697528572363311095422524805072378015788079084538904231113946967215757670824125411830423,28272896458218522603828538739595937772781002853965737646879230231931988710,2228552017807249618943146273511,37783526016212301490921,2179001773910124906287098079979,37635303532075701676782,309522645521220304209160958,20771683421107681580627747781257984,207399332772044584882820515491640145350871342217925878063397635672130586013898189092104961,10280480696137083064758636567218353206109052439093529399035880939815848158546334774065251494341378,28272963877833856540699102087466701452933401422200532259191228029096372995,28272963877841087761898267543706640282348936653911882172663250596855229188,28272963877838677354831879058293327339210424910008098868172576407602277125,28272963877839882558365073300999983810779680781959990520417913502228753158,231612120087236344340652219979075232901803670981559678647339727808716883307271,309522645737428272843041544,33208012896797813877513,1238086334215693915647080966922,308307963849053923833490187,259946208121448173377923852,2119595160462841941909056236301,2337507669619858438122719324942,1257898213499882300444222696207,10304662518261697237137446837463824,19797909841577877866270752046754577,3723869934872273547237672102674,3169263123504034425896656481043,1267801728500530172937626364692,2228549596708515042955090209557,10385802025136883935279261779667734,69128050518095655982700461599954774807,10142413177599551355144972179090200,24832019504034712857134289398332163280455485847185621091492430238832768805345840802586,10385831787685474004658636735687451,7302192384999163925776390898789148,84415795537810231953011675853434989341,10385851542738455350496855082740510,71786750255154611560057517348058442527,127329805627843412181958774094684397413395131857960064812296664539757213581029835412810528,10304662483201962970547867698015041,37635591797640520969026,754365772826754788701465309193882856047131418432416580,10304662521888474695981336509098821,10304662511008142319449673936415558,4215848693054024520,15543189163555104026118014415855028981127424868983593513617053885744572069126923823945,12549966921803050027303347130023502327874499589799837044169301078252423828070453536305299843132235,15543189193408193811792822755375170940176671481951896795249903265706912707789814967260,37487819466751491222494,842228240756741610438310692994686049190410081553869670678105878937087487485789006922614895386677952162788,30992789678531565930450872033979365,1882540575657921497872130581712982924433925957537816574596902128905932985018035193,34791863352348602489708451084164705705656512372178529961428485804170156426536830050206290200609021056107932025862795640908799]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 45267171101194733091378795911814815092032204587189326276014346975602080139149570268134158223238055796962102297334912414211905184968908066740376119022211289055629896732426803248903323901656315161326624208710840554477631666284950374026468872042172223491951069803754831156397571676834591462910716663179843730537879983198588175315869475470294746555335500335921638797163594939082591063577389528264704429037580556085345986134264535487644053829921729273371807151157283969447115387524637243668534080028201538007180898886364599700000730894764746219057219560360001234530276551608477067888030464218869648574161094058204076708223609124024997658683426203094382655739640885569624975666810020403198707914057656764062393245723509582811476143684914345962563372791489486469186774170805954371269637575867311720942827205797175998299087225110862757814953945673449990627321607139846622489166278932138951137560839059185085766743989693615927705517615902485611028571715603852185477608825091127912851433028466812029282037139189739759794066849179987883128950998682015757191021858204021340048259890353020768345888095531053089179782150592736470459941875273831014968543225427252456036887272304767342604579877972581256120531172200647486941532191636676288735963669145021652618112592778714097480566023191966580492464149813166719629014951253669463828038001963065595579945006011710921207060434509551990771968478812287141000561782672317238920375513174841049793815206934385966327426700224441608192311284699514677747284969531199655363568758106629802321600980279177941220253731536469672279848543217943145203342942786248889094856201599035018329680988043056882139392593422420145977654742036567380003628527452771630620276908343021416684256650342029669822225699324202703935299470429523421578670066807402289998590580287668676439111888926758771665926817058387340007788021471394791503433077355306290009232584344368322224209161425742424293480929330942340606809150589469405165103361303132643978803529711895882354207038168456814856417092195714955557318722330863382665066349622415427817912000325525035384318474238377434221879601836947497088611177193141745920366865019154882555873028944752247717562275345086583894634300754868616124477476150438242790651095290880945909401866708983839510892413736189580999573302077351157196760591073590708135713552642905378290120882292870205759839244059566797694395665836535614751283306631577591269430766062121832721180481866626664446260810072981556929002990102878191397805359418869606740404579195972391121411971849781042264672048894756252917617219226673175206062922293232522885003443937761901395755833251595177735514758932239739443479754249474120752722883321547046066570473275100651713050873380763690377586789406348875402291914488977239616916286876709792853866370663106308925585590795945469390532175414438697739334843161269577571669159800660064569568687942287348876225726018488913200122852964326056726908884148002562251309280115082050828436501983022440529373422200108437189378222080664)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [212686865177167964631703080961911335975,15543189163555104026118014415855028967241285746837710060991154020591389370192492702945,29856974733472189105285962174606583,1267801731894731082500184091966,28272896385815518490049754146568509457703832771717541896657880965228473673,286548627387671304760995146,1328613910220363751044945446242529485598027,309522350427358332196891985,15543218856994840622633111320804578084706772460559548253306190053514880629998315580762,231612009659252011769549623947147198486368717023423635813189525516927684783503,85080409535711157093089782210996252050,127330109584890145405097599584775499293908474366634976857687994350338095952505397702503841,1897361958441785159439238689587990409744649121939944803675277368667997856211086843,84415795448678549124482317057082797564,1897366487754667135569212218705454809184656612386055575109057251617697027423415806,18012661620580682785269751405686271]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 344413949468250247585901286463209001710380186608683932314953416326795874743617206508122274094763124765331659621063286137324415498367516907224845301398317679789286077557901772563887080082961536723080959948865931539225425823821211466834892904710840267682561171779082176663856694504188621719732733265046152234721168530262097878113260191941154475463250188369847581377631729360853656582790704235905164786044656431891680605353219820191058023283784720857223803090380265397732361143647225101320873579324911618546359520564722710437267905303281951023012361680781113352920474775942576691147535796631642123952835515770452950499369586909781240356271355767216587334627822727630895984246122407210792478502560354681686532112556665745892452023227166130070794483526517719256218676241179366808911294523111223183839360090034526577350847351626592867154698676010474019357969131063623124409599368833235558531457791175268228994797749015060168615120900108691420560727900318219415597619567076020208306789197661266979515711074857078309635204466159428988881235458948164784188188102746529302824103841696196134461954401985046216219235750038389275008497509812831910762775024786217789193331174450483892084310079356688774680969760938453637378469206544933485580312444395651624535007938297059091513085376718804251397281408312890869359901764799555943075031318100253105790060068887603091229000509317699113799111504916767594652585574793088047926273548648887374820208637604025701539054903583055017699613468911036216959434811748410668782052187000568710971235229204362279678299360527891468248411950692355603172109912208861113381471796372260193845849063284000694152223613970139067656275403191860777759882150668132738499205634016311239154985721565125904562306779245232349887603051091502059147484782036871678229501253993476457436639639911546678258088977665267573771392629709558052745876334110575194719538049860245969162524904812689894002638857788836677436903865798983771359708825066893060102324309131167034363336052416611397110910653915838033187609104277987037625762271520159037435766187631379110494113604800679700414510753227565407945590647585716529588214514892847143695878491364475443460078900941026255393354625153556775561448110846559711657399598799209368065206113101914027487178907749748645437619337301909126997614735458799007837384987436083316730591051159978274126191914995415333474814551981161407917476643752568076699501201109436734255503984771314304067865456505564131782315311713801772652516640108210001718888881561465283335318884850624209259384725142069340413177121312285220159392155394773605563966096834423539752829657581166040149683981644459158300304278820875819384351339394396064388728228226781771414994502497043186935430132455845676840311424032380661659971676957014054090118949352604094827213555812985545768613442284423575714375798475804403941333542594605221128488835272027029385571656024060012262088334724564157)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10304583298561663710102259663941241,79097828780239495008063209820724014716,3451281297096620909429901629219788752161112326354866826413785874378435,85080409486188720408187519901994626758,305891440447455566609854151,1709766039860482061696417324677295856561865,217632033277260507711712970,1285060426521840917223159052494453521690319,3723878398533872721526152507093,303474179122051077823409878,1043085767703293232594606277383654582678634952301594666668165512746329683661457106180560269016,29856974723800339592255804840259291,3783299521305122776650426035933,33507798548936882687172607150042852,2080014525801965701908995551081076813115110,11419370053894946336970373285013430024183951079,37634672962157171814121,20121408169417104126361673997266667,155537931696023889415652186496791195375,2525657630629509433519807606514,309522350535479910310227700,168832483719567635392928339428204654326,4558181610442862328,37192959791947214532346,2535607095586705468465411960571,25070088303933818263084100803047164,706470171562447216413640871718517923539099608842186495,6899417279363313820200932223332659482828908157697971189194801111235909863323617533202636672219271081629003523,10385831787681637027841510403780356,3723878398533872699523302993677,1259015563180340244726081394211090387927211881491227984997029805651342869770386911078239121171,309522350373271147880820501,1964065445032075275111234393318345809811040546031637634563670059900791485035065110,19148862829524552159539007336918808,195869154644657170305724185,102811064545501182494884490860217460140283855014504999753976291456181121201258799838342935761673727796,276877220794718876200480565,297423793991242609478184758,6081678700206274106110185520070774927638520710858800508731,11419359170842272489381832621414963662290300736,37783526051396674105157,309522645683385077314596679,2357267557714295065875093499721,309522645467177119419150154,1350402616338675437877422097699664854396750,3763624253738522689202814824271,308310325320554328553402193,37189807122657830154066,249915310332667626410971798233341538132,197400175179536548943342957997673557845,2525699946281011918794717638486,2456354750718639647010241392472,85080734143412216007620714575462936409,696978714916070380360382073191302662598490,25385314061759374733147,114018988987923521936078093603130340567382894071104569216499744244058381256946153896338693336105955176,299846662568260596524953450,2436557382529864254574740090731,3723877190198438969444404997997,279289906697023172663291759,2317690957584717431088516312946,37635411631660360904565,309518217960358054099693437,2505867516734332337680407637886,2535607091896960275367265742720,2535607091896852204368834637697,9219876341950002712525980674395161955936046458482236534704,231612340943130960170594666333557865949405652835007241365540431522276542722043,221259843825781730440523773,2387034944959824497301270179838,299838988308410160796545023]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 375615424760183624093867916169165413835066965937093560385170668709361805863205436008457365774314392252475044633904046234408789385301230720626264157338957226413155211270896851234927576693391515818715007085265180379624397431524680501243997844059098285518258471819424304693175143771570603187682522904728686755440096218064654564808760285225902630624818781411046282951035063463776809183168364812819368271727883560944288033354891590142909869217726268363711141521817939407868163202433561554473341966052071599249948415205622435486885433502303274436361050745893445086458210234688583628161973667339666260411405768340764410572600603429541543795827579239440546642224279500780565199786856348885649468108384826201466438498706183212286821663291047959148678316168227408106375127008085550607920157894229138319605559924283148349106827102047729257790418355768023646308702802542568482540696670216165391455970405351270916061777038964938181266528335399554639196194342346537604551309589203376963636701082365594443856529908829984399956947710094168510582429955256832293497687522909717299387320953436325186522633452243771593633255311441077851988812537368773699241687028112564198768082377448165917801432738087744450717976594296723591682774021237900616730548000189629960764662769900728439109238061403514199048304307367473394643056905651624224674950857898820728603380229585004032317566819676699464012206896714170485601647400043428206552740012495700156405712547897419118242275713676002684203833943284142945812137959264367669896752885522068632982515863314587870134482464057196331634860494707818733293277787046935304335578207199951273864931487609615507218993202846410347943686257779339278127812106513570663118123595249464100874521268173401592506291948947317387389025193430769730317077838406356877490078232774886368222885735586631691200316486098022184925613769008482648922267727336567272227645504645138985751926025497680549379321738664806422099007826718783848926560554474566079698537176190533230771324356656060245972498664301398677889644935546293545992653924537171953066940915768799800309972909229427312746587910874826447859302975012700790296315560735021664437633010221634464594808447983807097015872567785838348762077889181288944959067923710766884295466565272914230069011575737572678335941362916023195474723796086798547510317623620212367257383538889052377886129926242136107061494749840659948707387303512668816966674589560463066128827075721551737878262069680963152054617666457152588507317124982912407205159424227519448597131358280383000331731533762436915175103080293874484138286313170811190540451361188088468817796680011174396453102293618617336507488631301712307139328395554871968559116282449801359323584487073716637614806891768933280370641313913844589724297379470275791820566743969440787930747041617567931650956088452496297409621900874124503760788223796536474467565134883729908230376138581731937398582811359492491679373549576975048134928364407032847008494038083057932439937082677905466890678764239606451281319203116123494352724758158708573324426812558889047318959472892106094151221863240698017507078353585828948030092522343473863986200329928668570287080435708090969622152)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [309522645737428285191499787,3723869934872201469844639756506,2282725274613654730539933290905164076605057861245757514447381721163149676957872416,231612120087254444890782762227928089801521930265125893945218275336485220593982,25962682755250377431154673724076379,212686865177167964631703080961911337308,28272896385815518563633486081708022837767797754855549794816770974396920157,1393966071032097939106703494096485037060447,231612120087265963422684010670223174585799831718660773096277710395528660857184,1897366487754289646949530063955362893178942887566634577428952869945415180024230242,3050430545531222493149334385022,85859871428429355114685473765694466353222229360481915350568157892273991116974345771713272830774522243,1897361963411595244238632191587715718258030537622782955247871939795891300714099076,15543189163555104066571100060419042126036043460250129393306226388846794977204774056325,15543189203359076480629621420271891080988289098404392974930850980890983764816800199046,217631442927400348351377799,1897361963853414889712006252251663773223368626478760597630127616822133985844867464,231611567853126003838513572574103662543650007753798502995478822356901046464905,231612120087214952781407053282916370541140553853006308284443069419764853977482,231611567367846963829802056269366327888299423404189138663456938161155834065291,231612120087274190945470616700433949431712618471185686775605878294845403902348,231611567192600728073285517981352033818678796802375857050511822572916657041805,231612120087264317918126689464181019616617274368155790360412076815665312248206,3031205339443181332135467389105396028001002856522323755022406014262078355062010261,203423903777052367725644103689257863273798859795207763393403010200303567020999108893389206,231611567691366323835609733805370508965211403470474735466751460288848878055832,15543189163555104066571099859380108172928000922850434459264227196512050445157854261657,11330128960802594821532323974682899872839152026,754365772826754769422953653206895227905025370527412635,1897368297006263686335319472342804425403269183224897567587134278264481028049416604,127329805953951028440892447173365579958333212526078700564991344783955082942556431027483037,127329805953951029214171124036333843248492551455479694245846031403018172576520531379958174,15543189163555104066571099859380108172928001031744779801370530565316455566338593304991,35418919665189675905441,217631442927400352914780579,1043085767703293235309366886793558803682295736791324776332617676116604050147048305422189605284,15543189205168327901925925252803879021911855122024658251713025556032404382881130951077,3451281297096620918412290781458497551199007326351534793563738603467174,231612230515135109067664405591269930853664916976904495886088316670373861994928,2186386256367722370325093482482009052303545048401810199790523481340344161209037233,696969406425897053925368457537443566367155,3023794645731993095628358846064840001898393602096631339652853553103353535368475060,2905223546352981311514622157415943584256645137799015402076448987079250490617180597,2942277014908922494050164872618723714769691532892020382569075413961782692101960118,2882991465219416601993296528294275505948817300743212413780873130949731169726312887,2971919789753675440078599044780947819180128648966424366963176555467808453289783737,3023794645731993095628358846064840001898393604755411889390424982769919608721715642,2934866321197734257543056329578167688667082256532199936208121558251842325158244795,2971919789753675440078599044780947819180128651625204916700747985134374526643024316,2912634240064169548021730700456499610359254419476396947912545702122323004267377085,25317301363774973740583614328257283988044817453442402191879275744357578930722859594175,23617466083077460803529085159786704944732711327690391071501527867043097194034343752128,70000300925135898080496300331932333832325316803890669324506120012939636753798365833280560216380944834,127329805627843412513350450048041846152637511848098573090076463519606697292645680429052356,573442465178713277075425692319189678754415578079268761747254722695404419994041214510340530878457906868678,127329805627843412513350450048041846152632031216964027387510487388563338945651640347079111,1897361958441785164376354963303235860953332045542826851841974737410370780726768073,12683466111548106907455750747268509239257240525957021555711130034647996618132003317513971413692878,1043085767703293235309366886793558803682349626377027018526902877283347329042168629033271701968,15543189163555104066571099859380108172929562279943223872809568719820146946478036529618,15543189163555104066571099859380108172929696106160583201548533329776418319442155352532,102809329023410585823691259008064817005318729697701277342486341262594390515337386190433634226442219990,1897361958441785164376354963303235860953326599691184801865676370368844987515220440,127329805627843412513350450048041846152637511981886697434881231928738904497622637655241178,1043085767703293235309366886793558803682379561950581229453361417204326532913303860448429289947,842214023359779519067678793794066980907571033683666958671867390985133459313818910051929804092846034072029,127329805627843412513350450048041846152626184050639822559276169848266506733972052798222814,153688423239787627530079685777227019699213880158660385255493742519849639096563437623259616,842214023359779519067678793794066980907571033683568863989646680342811439913099768736218478578311545270754,13618465628667621612537239908904535906036486598642918021908075613092490628537648552228473155826147,1383072382910393737453083931470413316436453,30830530399284500837718460707811814,287758586387105632583102951,2535607095586705468466754138602,115117987725322692403151770074735972133266053229836240623043820942451477268577952179411090071477858795,1393964740505899149042858482701532339843566,170161873746813349531345874204339352050,11329932879067261657582605237967762804991537652,3451292827882332069511618507914170911342688419209253990754698348769791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 851180707500920296770860685176146069040277058972155819137540091505072625399044818490170363918336742812810546125245027827584628976532897349542166452949194930356042981715698973775078965259478214886021675545859749075368669583623808618543598231673366276619278895215191703060394544917052950269394895885427540157192424422182573246856203707669714190868919608363114655926852307102577643377165814273078480954104080987248142033014067441333274596766358773717964646479709833406111893208645657078655768342228098274330793560213757246815986770562204432028899746589899265132835185499292657745951959787130054586076384375522297450473459653111820946824481415158862407773553189908916616059612774592305241545665431858087621654211053112084330911544117109595371031706551818916108427662038887633511148667108476358064525873621047496998047590882706931244557335853163793294419462674868066855468561962572550429537224920167987228348209682039595163145216209113726992607369280920061979881481046209225239406524337305101263497666740102437267825054157064188753395951608148689500400191113245098931129948089427014378637989039809670287400297674420030804721847235847807624371924842527290559982512117304722529422025739771209836729907648830301091574658302247513753478178597164257414885122247381513387888253907937139096314687197650009125555923317994840657834577824123267391837538246075381536880288972725707104945388252109684095269406403072426447832792449821623086387435731476061871110366131532118925426585394156200462945518123389695596709630907284244274353468797385141486692524600020885307860992991713904976408155222275926419947438513294297210633638645749549589358721124238238495865419914341517252621377109827383068285745556719859670847773632322631395057981155001737066725501373516569609737335807703960495401938043426332213271501821897713931190822110240030028908768372077526010565736005292834824189511803765363909710170144656391361137435453845135462878709112611488470380351479568879292498553889327915017094413639035633076090962659226225497715477066590407177910456760212213519760999283992557028911986197453947774649763313776584685917830332048982508791489424489143249825898559019491859429066638249578817359080933045100097804583918764989783321487481030133855688548171066054571522289538948331868235469314522186785650157683206337950521493214218618159211432835993283703436973987113498581648432605694461080992949234009159784880836345645167334837466054458567723986647737505529129775589537629551730903674695282297412248556776571877440940659684541013469117541935815841905880683623240392393887393003279499477670083164797500098189569868978288998741508136413941516173996095155062728228360617122736071543281595862778880495569703411251223712972332476990426441547226737783483700199547427700280160281537750066342190342858465447002095732397270123225795154579275566650561493620110988091419561088650885035295244823620413263175466047124846134545040736400612638175984158331856490586584441761224853018732033214962069127242933609377580936927527403414493061035744015125227623785584678949486450493989091015103738280515890168612189848706394605103968183937693953310350196805587052709491041730468121386791773262734354968280557401919129349837291085884391700300413)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [25962603507745049944881226211930735,19428586284215732494358995423198492303016397043756409873863186358135447306653651645040,231611567462206777164829295550700880692868129382903465234004424426920864592497,245252951054120384636087392799660192371,102809329023410585823691259008064817005318729697701277342887754676167941731885029119341304733549867640,696978714916070380360382073200099560993402,170161305423332514079550207153865273985,3050356800613450082207563690627,85078462147038647871397888329136255629,1307904426612367910796855482408868821241195348803854595783252727519187953866685510423644254867,2535607091896834189970325156501,25962752021863400093065534578930326,1393965407391843899898347336907834735407778,20771703155600364181283541454303908,299847549129044784972575402,37189807122656219542193,291385216235873573263618738,231612009659252011769623207679082337999748780258061767142264869535264449442483,309522350535453520957977269,231611567192600728073285517981352033807779125614346778600566970771633821659830,164842852383184686497463024529152029369,85079273245348761317871070309357367994,156867727846904408840717657774124085950,3050356800613450082211859149503,1699015334068589239360397054583469428212159047351267165310080347867922109371520366719252869830,127329805627843412513350450048041846152640070501972413849823489588643011231542964661465801,26043228021892487421968038851883723,696973394109864600422990007352034413654734,25962128096456822802569694965969615,127329805627843412513350450048041846152639705126563080459479940774976895708891117607924436,10304583255039596334212659381973727,2918653654322000611,30505942512520507894598563736072932,3833342416114417202387516213245815752950281321945054938757205476804958822284236218697997800126975857951434782819234231014,22888965248492812401934286944727885354741808904627227790314510232183948574216348971751,80427462463830565909431477364587803369,1699015334068589239360397054583469428163077279290517430797504088802116991345335391087259071221,164843014325508965640800897648511595257,11374730441238154564039822926888709615152444160,2337507671391592660293560709890,4143782301849334533,19428586284215732494358995423198492303016397043766376487633626358196996383361624650503,23041728526713354999686539709657888,4449996285621547886,20771703234185117501003680843969391,231611567934005843839965491957373644726610008050744349837043917377240283689880,127329805627843412513350450048041895234407033608685236168495166342832615451998933545333662,1897361958441785164376354963303236592328702255611321689120721046139752985943356320,84415795418924465966611277480025076643,127329805627843412513350450048041846152626183559990759090292549193826717264751938563617702,20771683421097941411460480141144999,20771713043404938119339533470020522,170161792894517031399865449619157726156,231611567192600728073285517981352123086993804075970927529957813788339858256846,231611567934005843839965491957373644726610008050823577999558181714833827640279,34536232493499288105945,37340551996455952823260,24015472386006087626070777938883551,15543233678382925998121147129259801283335498021935482867119247470489939520451607540731,142172290926398485703571885677732627775576265776414222422645539724614084072811224558756103715493455959202610530583069091515576273374725059583]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12616743810230954145104923531272570086371655243418799101768757014060014978149829787703783813508258393411817466957045066427902558229047950686877798762235144202753760735504519369872452915289844307198647910055408004309880548005307505413188088699563614437228061556771872599821438111072802970487474555031576535274807971456420190863090812464181641879920345975986939962325611099882286787406688726198482514070489515649927863241192891307835757490579488195018143478927728099299032805560453921165485630979406471228197954094837883317247260539135440627974367616583338495870047285930959505429566469905693179471342264842489070283120101344495296947530530235180637243029309440424851921397919945337795553726952858648065303427387746245546398676012214788612119468902497403541204125449385482297761166644455642745749843805498663428136001111308394434214918217402894075228505597144689039226613947465376042041908435117326783959643363830761663167996751608028289817466172354703042229665028206026948556619832097893697123827291656359609064702869629877268351586249802721612873751177718229507164682665932868685732649014788632200933772349624900972805177162740880510490329034398416712662429115946745378441785403758957188866813262495793055414159310968666172108300653472268207252430128677548166384981191034675002061888404157417720335766687956151085214686779209514526373791988232540589190021364257968957657052000093763445050576936253120452791325324409821385276250932996306306898998945988221705427849442525459095741079084856118670900856374391161622364203045129936357156174030623440601379310157687386257096665814235451011802755589948644013212354191929830424713386008005937963372494085353741615425867989890787764613856311166254782082865386939496860729778685413378206141641528702392605162194345903153341477981236510116443795866987424281477562817942937558640723783795389977774529656632502742639778413645104553310305472469882080605919387704825714599334732080101088297812663687502466110484848046901237142884404717621042485105600795983652037513206059062932904870753512395089754776272799115040071944503593422823586923797035567105089329882542716483961519741521692526034569527775485216218654292136780526126615716204248515598758764864679399290889330892658890123478368237567442918548771276709839648766550881783401179856280626050835255446613982057156941322032629534032210937596976361633229615520009717245605553333345348237213304061443041132082793879211092955944873241986212182096761432632190640067568988282276121552170225111734620443286070357344231525909985800638014629636583796631188877459265728651833637826273386642938520902404172420677857621367031279057672653724340261320768439013051875762104287451690094517052830707451597060247051816820609706328340945069529301321374423390182199528717515035550883738416844500178734224982747125178319638028622344364462517707333324371606687704025895742867057802994694020973382483298351057113948034533316065952637299893412773646351007645185555624503718458940797249854291972153775092627106284483093988878890994649499058981142105805660361044220018791229564493239856145657898356651537908944308526311952984695220180678136255340446378494578898797860383746550256202644866140915640)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28272896476319072734370787592452837491041260748323849317378007536199742564,23041778044314926414897535674627173,4215848693054026854,3169280050826692269940902638698,1393966072005861584883603602799745913304190,37340479921269728851072,282921259560952854538073378,231611567192600728073285517981352123086999787061928917128994268310011426649387,9817805417297810922429209673676082,231612120087236344340652228961464385140513799409571083850696305957988385895732,11419370061872342790347692299754901018277033269,93181791801852196870971846927439979839305683744055,12549966921803050027306061890632912232094571496302887181540268066344221061170805023712487452652863,276875449727126210991502656,1897361958441785164376354963303236592328653244321529420808509927098226807237719363,1897361958441785164376354963303236592328653244986143418700967863550130337377891653,304684727138066730312480071,2535592586705838546647901320520,35569592490193611896140,34536358631675202614606,170161305839356538904511919130093040975,33946062812535436326224,33945918688535161320786,8544958609025378183654333536612833719766372124583889283878179268153639253764193262163727911695702,3050424504739119251528302048600,3297028590788556123,8544958609025378183654333536612833719766445732258508015700619609129465016621423765228394054989172,696978713618045688164392671673345446294901,3723878398533314187198811387273,102809329023410585823691259008064817005318729697713251790999437376114924163312013720773560686460482954,2505894113692731734072867927518,23909808916584127247839,1715311621879265128050544620090744453451489027537041862257327115211058839358388416976849122797,1531978384009161380286384508133900418956856872107107523476824284469041559049096116673241069040,12550178777526574405343306399640628898279942926015903563708483005329197857626875105706281662035442,28272896464800540833122345297368053211809443095712848148721092211424310771,1393964742047600019038588744292291431609846,19797909859713536228197193616963064,8544958609025378183654333536612833719766372115604422867245293547918864683604745663929771893929465,3090490889796009758573330112317454154718923015673592782667720116448616667350513147,13918333616689883048840372671147781555914006915901945993455283040448899532993974144876673613215231]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 31340476072487699334928734507008108490192232773267530112511211863391482275521480738099163280400671591700332058009145188528475288995755538996095819127152662359928200009250483144491692248559369283516585531258029126557057242752814475772001037201239263908824638619777393393136014603699391537875516364679308019303026485240888134854012375211274459590463702020627562714904954264196749243092167520236623181887544564142239998324757018470079699520444736986438296020237952319573390860949051774913772391785248811945329912849055620777695564431608636875067027752097154601665278053495500311631699464664747615178113105779830331762027818124963830190221269238523184152174546720834485855568660311534031182669979999177393246472716500210916857960911355152434872261412326465882024876861913684088946120195530629692136997809877599931454227680831061433808381832743107310889088257274245616975671875364436795459980445780170068694024508215545598576227130510049693424605421890599984840625424622505389457428864057577568800436207998034642513970494366572621098121664083038361400547389417778542508487077209458892222860546831291794556974747354181421278214157703161860024290202600487680519736017883431681616834466025453216627803495138433915050356633571658623322468126742713562303195980362797014979876606712863537082753346154948676659820986861367193087368697664110338072289035694998994912211149070140798137290056241227126829166070661625730853041763510695506835581933565034077924341806617054306648864556151244586347638395316020683720970781264125814959817773844815229965805235152901523749054595753783338585717223585840526978515969667355403254847391251585074715589367571097475607525641169082051312750974450905658974488656095151641022450673670131471707865522375036245643694190313653954177464934673389390226603378014653339305333383669753712042030780539130694449725248724813107211062651274029989785140972834037921644325308227114683581843247724380964026187465225504020591356383273927157916518606951783687503144492397311113904494431435418934769652892512317413853439184177715402911797999781076721336834385412825118525215795913167486045366301967966220793991402507914763652736794962971410158401677997118999949305005143695762724043328416442601825682721656063977663515816164702988507471991575816539117766401943560505102731900970665022402264928391219467078638886933223955649918784727794109599962085366606901099900738285120782080464422025204988010873126941361302450361279206748304832643664541328403326699944301226900919487662001587112946659905725826729501598181557018805467990829191572094142151140737086746833952177588219523924858894266650115538578169191400705514195565703812248540993625836129036533523051237920079699556515961724587080090173576337395884152471154728931275038368548947501986329619467779650245552717137367128961079347854425196945136834949028668274731870853425327745479720166895861447941621754565326033470017261467316232054253746407216581470761382663659326215419497584513371338027072600344594943064623029060972)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1897367392379986813482306810603683273553223001208979187670264331368184387667441183,28272896385815518563633486081708011945408986295362429284569808907090540070,231612230515225612621835142892780675679215201792563259910153521557094664189480,15543218856989429599574043175379292265627172928541370743160360232022518462479038625341,15543241089076526771896078922357562780601311742317077587655836189629716265549037516350,1897368297448150631298779894941701384231695073870357862670290468577652304509711959,1715391691406409329222914130609273495275766450611296901450211830376850019218717822246475216741,28272896385815518563633486081708017393249927614058607235499192548500387691,1897361962086190346188172438002295922549971454445434126619641084476467506528073580,231612120087193560418643806635176134421257676623346003355409890328940209190767,1897366487754896313216433129685958331669795995512061269570452471308803900902946672,37486108081297681332082,231612341010568673443289662541584164798354075044766009144155506349315917297523,231611567718387154974899329192789479399818873450957865431467992837059515463541,1043088755346368963930116170559941115447540478181369793434614094332206964491209793975115265911,1897366487754896295115882999152691867965134987381205714760357949339425404068247417,2535607095586435232696021530493,231612340943076657716685004547363727296970497911926261456636910495692242237323,1043085770860485937377967446491035609436936024595242095874251528528745201704397207785696081805,1043088257841007345498305833695581845932407898027449683396109867945868940726936998953108846480,10385792173606578073745673296328593,1350403942564537833399225727999505953961906,1897368297006115345744178004868341004864921209345403708191024011174076003772217282,278652987623677910756531316163236986294768668399808996755051511417717128116163,127329806028024491862083071727837696731066096007133504449130713936661258343497425734285288,3437809562535771750099892767533116709357208251066516939631989511206894,1419779519232824561222220736814083794212840872470603361770145926318484354014766373310539011831978094910237567663553231278748386244607]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 99448004698540528136672371078073869882466056142468595308368126775660001308978061129041762601601740867329154275296768866640654595227950312537468680456583706236643125187141271871061096965142579774626582084887468778987396743535589083497159328194099937290341458594900215658827115680623221920121009874319020409782960357305231898887224438561533214772197012685077681425318022384324043510519898779215135328128108371125114048097320349381968806040769334163852465549111260891544736125155515827600934698998792678282108964860561472107781718987227420378983270933805486761219192493020004875899368890153689908986613482704347052236888282229177747125462881611657633489090534617601042369545815148418283197190775501744635080760006850997190405557824088319677487263681287550043146222961255242725105037292630135678022228022930135205925319843286356082352814020874722165876075583843153180569196937061263793067506107360578669454767071890184351056761271230633911316487922759542182344897430229357562973581634412951216948653469187149104098791559564654865242768442546855961754295335584496728739030922996331123848492075861123708465799867233356908047451795908273859616633399253771625904661168275954519299261068076046207263900697670506582826655956816747060501817581016687172732402625119653197876901351058648625165637136253566702447532700630143283135402952609292866957942396575142539416241053021953933208304256534979342738514951054951870316473932693449318373762581296152108136642163625972183130948259188479057304427625267568272248082643471048399417044782964580638308396472699856180012101360996020990283979385971401227373486033723952855073594735154730261389202016713864238221795310902404105663039972461706254272233910196110769947597178883851979239339337015532967155996932967924305576156457471868521908308616859133660657018295436529109198711221904087977805760684777467522554837256640749580350558472011934990679490635780907090674625904893668692831900663037723308870620162926983313039264151115738629301602502225767842436053829774546044993976556089214432939915205668347321058312576603032262450365707068388782161719520720310989450038737807685843801735442062107013321685099490392783043694341306722556912106868326434123007825835696569928954936110524988234360896252247037639135897237655210175993377963957845686546081901806428478579917089546045680569558524155885322449739201366382676138004671155487438623290726255709837950126515656919823992791745900590699862431653546718004409190762346489014020164669674341487834232781546319382638934326174027469671961827451150514711901319187292762824122868546306110009112896887685616721727432583366418784230286469096136377342149281954876247014459653155015535026494606066958418797423636849365381169604775773489825982539666970954061047826537198701471546041643321444337050738269306420052218175496749086074832980890619764872261009431941147771491965243938834807775002014243720710747210499152919030436027830051474696585753259660357225289441585215848471685002393740946466235144023735998475203121101)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28272990837777912318931274969160611242305968983312064075015271262184224859,28272950397857911592971582968637980712195344529702972327704646076628678780,28272977357804578743611377635653067731160268185657287095469765217745844401,3723869935610359491758892267698,28272990837777912318931274969160611240975604865580213965793414980849056019,934043557789069491700533927297373196310558496659463633540601465084506629592920637151357162908803782261059,3451281297096620918412290781458497551199185589717191888323324077357392,3451281297096620918412290781458497551199413370684420398293905516214739,231612340943076657716685004547363727286072155139962751222386337225504375912945,231612340943135896684266638934073527697153851350583396890805686591489112488444,658861769014739300765089212932862632049151]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 51181427696428598979421162541012110448742474202828534046797746423702499589833192416265932781348559356754085563636911593851958089915906284433972648010992946897860535439075910742121667462173309446635557703678876618400458880289405748413142792465593513856846844512618773781860427910352065651844712870983405139220325400695908539948458092315906201213807992645539201627443292080168444285561129337108619404023973772397942040735514795754539731687605052097477617803340508503795332599679894373457281301092510756377849840062970683681921196327289657927124542761923265055679874736905882518422010696140249276273220438254770009784926405102890772567641086100617948237487783641799362718176115223671977849768643745863672722582625917021994778398740159073006899258584445246103073289763338782648358209236553159190778351472096911774902914296088562581784286271718611125519617736160607557526918827628929752561897741346477358877319682772524227361357763139640753254019044144838356436339311209330642953700134653683212942970741691033045816654256110712340611272809603627410683821089307527754509580302810126273645684353790629952733566541882089985251684949278982504163676800171742111760754909424249962856264259486721167251282558367914353491924381230562201682168918137050019155083635582183853799407569778736307654117770400252899987214211018804258003679679872126195794675553057284160023480918253080052661778146725309996493552976940227382553004194526330292613224007866030324741448164500918460037810886170508214354038893774111541859821419634399340735031908489482580340915392009155807468185339576172206117940121597677241407352470401614002427306703610856675062241070724739964644102076333456162502791026133589054167719986791307060557262236170491914866143750005324532031060811577416818393212450004999176257432823591558572560816770849939007671001575447175459136856952126647551128779196809689157537521475097892687081325388634560815357951286411318076522131875466128183310019560714306643012704729995431590530509683862648759707212460646273735258945537399000055613202883359080732385063300474641289696393740887425526640343407136318248653907932079783075187830729058801677988367699749265963687983280665267414468971656114394835650442704121293024950305161046467817233795052321740482082815007694599173598406715776251633725027532755064102776415761941574365709032455314917363292604118342389594438184443742570453224220231289328409414319125895524019879538265122410054877946350496455101406578623780222807251162851353100629422540599815979322402551233953320354433933783154305062452329974212735283740180401607341838002995953892602559917632142180888781081838009195860987746373990335385236663478780828849686772939240794565906888939840180677536052131214819740523156839115704514874718585300663135138394222859896466057768069271718791595782582179060071805657824440120594167807241829867707226266887360043852760392876820265873839441442441470296163763667119697168436104)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [421298986461989858204625339533508001855330648170548966962624412208]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 49 s21 14848 (Replay.Compact.unpack 49 14848 40474984264143553098532632782084181721021871948544255339098337455584993830221395899967365224950031891963391348360900890617572923070754752720601622402601544800688341981109069118383724440103912953979073851904941641170358852682649182080675508726465034857517379355464)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724117706481557373476080679928637315582680907031452319744 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14896
  rw [show get s22 14896 = 116244402085899461818724117706481557373476080679928637315582680907031452319744 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have bit15 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h15.mpr trivial)
  have choices : ∀ i : Nat, (116244402085899461818724117706481557373476080679928637315582680907031452319744 : Nat).testBit i → i=30 ∨ i=41 ∨ i=53 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=143 ∨ i=157 ∨ i=168 ∨ i=175 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724117706481557373476080679928637315582680907031452319744 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724117706481557373476080679928637315582680907031452319744 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724117706481557373476080679928637315582680907031452319744 : Nat).testBit i.val → i.val=30 ∨ i.val=41 ∨ i.val=53 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=143 ∨ i.val=157 ∨ i.val=168 ∨ i.val=175 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
