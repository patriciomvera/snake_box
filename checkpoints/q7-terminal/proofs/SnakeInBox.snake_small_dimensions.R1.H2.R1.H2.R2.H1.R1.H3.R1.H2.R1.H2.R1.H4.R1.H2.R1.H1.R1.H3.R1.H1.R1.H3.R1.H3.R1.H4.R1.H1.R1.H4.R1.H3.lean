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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 20341569134595))) (.fork (.fork (leaf 37935634227203) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 7379454313395251101828) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957888517)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 86321394720901) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 95118293049477)) (.fork (leaf 112711552966797) (leaf 1171471))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 97316511015053) (leaf 97317584773263)) (.fork (leaf 7674638256168252833928) (leaf 1204243)))) (.fork (.fork (leaf 12645793161219) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 99516339626131))) (.fork (.fork (leaf 117108525670547) (leaf 117110136283283)) (.fork (leaf 99516339658901) (leaf 117108525703317))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015)))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 47830836387863)) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307280490633)))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 32437539397651))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 120407060603027) (leaf 8043618172539877081226)))) (.fork (.fork (leaf 1286173) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 121506572181645)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))) (.fork (.fork (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52229017165851) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357631633)) (.fork (leaf 123705863954589) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 8265006124671624741008) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 54428711542787) (leaf 87650737709102135901454371))))) (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (leaf 55528088969251)))) (.fork (.fork (.fork (leaf 55528357404707) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528088969221))) (.fork (.fork (leaf 55528357404677) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875364007) (leaf 22542605918217))) (.fork (.fork (leaf 26940786663433) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675)))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 59926403964965) (leaf 33538393350181))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926672416805) (.fork (leaf 59927477723173) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130303739125925)) (.fork (leaf 130304007577765) (leaf 130303739076749)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 97318524510375))))) (.fork (.fork (.fork (leaf 131403519221927) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131403384971407)) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622121))) (.fork (.fork (leaf 26941189333009) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 132503030849681) (leaf 132503030833297))) (.fork (.fork (leaf 1466419) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 101716973740181)) (.fork (leaf 101716973625493) (leaf 134702591025317)))) (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 9076653869361651925158))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653868811560468630))) (.fork (.fork (leaf 101717107974297) (leaf 9150449853405299277976)) (.fork (leaf 34638710399027) (leaf 33539064487963)))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723839311917)) (.fork (leaf 1564735) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 105015642808479))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 35738221944865) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125908377182341)))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670170696942895236) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 48933166964805)) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 128107668906183)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 13758980235))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132727140427))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (leaf 101553901283135817486237712)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 132506252353681) (leaf 8855378520966094717072)) (.fork (leaf 63227623530515) (leaf 102157552558725185994768402))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369)))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 123709622395033)) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 122610379350219)) (.fork (leaf 138003542139083) (leaf 121510733373595)))) (.fork (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555817045) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725987057749))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828)) (.fork (leaf 123709890978005) (leaf 139103322218715)))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 139103053652125) (leaf 1826911)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 140202833862875))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051153) (leaf 53332690051105)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025113761) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746396616225063072)) (.fork (leaf 1859683) (leaf 63228697403427)))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403))) (.fork (.fork (leaf 133606166782115) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 130307766132933)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 57731273252903))))) (.fork (.fork (.fork (leaf 61029808136231) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 57731273498665)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 57731139051561))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 132506789388489) (leaf 9150666052579048063144)))) (.fork (.fork (leaf 9150634525732254580904) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 131407546245323))))) (.fork (.fork (.fork (leaf 130307900334283) (.fork (leaf 131407411962059) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069)))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)))) (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 62129856929895) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574823) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (.fork (leaf 70926084202545) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))) (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332403) (leaf 7718330419)))) (.fork (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 140204310421735) (leaf 140204310421719))))) (.fork (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696187) (leaf 67627683504187))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 2072701)))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))) (.fork (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3457297) (leaf 3358995))) (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (leaf 3522841)))) (.fork (.fork (.fork (leaf 3391773) (leaf 3359007)) (.fork (leaf 3522847) (leaf 3391779))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3326247))))) (.fork (.fork (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3506473) (leaf 3195179)) (.fork (leaf 3326251) (leaf 3391789)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3342661)))) (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3227987)) (.fork (leaf 3391829) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3277149)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3440993) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3539301) (leaf 3178861)) (.fork (leaf 3211631) (leaf 3244399)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3359091))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3539325))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 9663807495))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 11543085063))))) (.fork (.fork (.fork (leaf 11543830572) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 1105999) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 647179) (leaf 1138767)) (.fork (leaf 14228217940) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 94567664025616) (leaf 98965710602256)) (.fork (leaf 9664323600) (leaf 116557896908816))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 94568200896536) (leaf 98966247473176)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))))) (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 11543371820) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 12080242740) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 14227767375))) (.fork (.fork (leaf 15033172047) (leaf 15301640271)) (.fork (leaf 16107044943) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16912449615) (leaf 17046683727)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 5, 23] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [20, 0, 48] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 23, 3] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),⟨(m.upC 21 0 [17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 25 1 [24, 27, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.upC 25 1 [27, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [29, 30, 24] (by decide)),(m.upC 28 0 [29, 24, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 0 [24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 39] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 16 1 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 40 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,39464439815,43759407112,39464570889,43759538186,43759800331,81366276542477,151742536912910,362875617185807,362876690927633,433245435105298,433251877556244,50583172648983,332092513292312,340888606314521,464033908625434,340889143185435,464034445496348,464035519238173,85771840229406,94567933251615,217714846175264,376077273894945,499222576205858,499224186818595,19596021796,23354118181,27649085478,57720213544,53959954474,62015639595,57718050860,62013018157,195732667797551,195734815412272,230919187501105,230921334984754,230917037920307,459649822396468,477242008440885,512426380529718,477244156055607,512428528144440,512430675628089,398961164933269543421546555,58794086460,55033827389,63089512510,63086891071,34536232497912903700545,178141555494978,204530908565571,239718501879876,204529832726597,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,521223547293771,521227842523212,21745864782,25503961168,29798928466,55570829396,408630210234900743977504853,32174977212080062009430,208931102888023,490440443531352,477245765029977,490439906529370,472846644777051,490439904563292,208932176760925,204533591281758,490441517404255,552014168559712,486042931925089,490440980271202,490440978436195,34536448719079703908452,244119770468453,230925091967078,244119231500391,512434432610408,525628574109801,543222907768938,244120844341355,239722258862188,244120305373293,525630184984686,521231601340527,525629647851632,516831405510769,31947657330,33021399155,31410196596,31409672309,31408623734,33021464695,31947067512,31945494649,33020809338,33019236475,26576785532,3664450022650534889795930886269,66311590014,67385331839,65774129280,65773604993,65772556418,67385397379,66310475908,67384742022,67384217735,60941766793,60940718218,56645750923,302267762492004626020765836,274910391472269,266113224183950,266113223659663,274909317206160,274909316681873,257312835670162,556418657849491,556418657325204,556418656276629,538822176313494,538822175264919,538817880297624,279308438048921,266113761120410,266113760596123,279307900653724,279307900129437,560817241297054,560817239724192,543220758712481,543216463745186,279309511921827,274910927491236,274910926442661,279308974526630,279308972953767,270508584964264,270504289996969,560818852565162,556420268658859,556420268134572,560818315169965,560818314645678,4107749085576597680,30507002302834934255472677865918641,379611858025047785011482803,25962752060549764298613802255945909,3723878398533908715133967536311,35421856170492501987513,295012731564574974149791931,2416686261896018120986900336828,25962752021863400147132925538177213,394127675786517427570020544,295005647204103767823323331,30506011840789485172599468301488324,25962752021863695240977312612389061,311907879299243541086212295,23909610725211147210952,2416152778,4026765516,6174249165,10469216462,36780085456,38390698194,40538181844,44833149142,3490025688,7248122074,11543089372,37853958366,38390829280,41612054754,45907022052,129756063437029,129756062912742,402469848453351,398071264547048,398071264022761,402469311058154,402469310533867,391706724319651455163306220,31289353326164871090413,33650536567599693697262,33650680682787769553135,394124871286943072905269488,33945864629959086248177,186939257491698,472847183614195,481643276636404,468448598135029,481643813507318,472846644646135,481642737668344,222127925072121,508035851194618,516831944216827,503637265715452,516832481087741,508035312226558,25962752060549764190503219527389440,25962752060549764262585005237047554,2337514919485463383937099796741,2476167837747515523381427867911,110874169608,86178107657,37635807919851809476877,379619974628471217820340495,3109852885197285618142229631248,93181881081063554290827707446968378520659747344659,305892768649057683332469013,257527913381994995692802327,111947911449,110876397850,114094936347,29856974723800339790458176694391068,461828554846805744978694430,461828554846755158853521696,473913975381508598435877153,2476177510334555939557612818722,494455678061052546466844964,24339961177120203982164849943744806,116243075367,291385511383846930658562345,461828554846805749273661739,295010370147117758516138285,3268312835528038054057002471727,291386101679666085457367345,102823137587,30830500685095895032031022117589301,102286266678,113023684919,308311653576219430940381497,102284431675,3773395991840173693419877044540,696981374102783336584288512231770890441021,3119763651097492908273139454271,696979375635865440794415236090395668844864,478750269027835068952154433,267197991683150166724317509,37783490022612003590472,267199172274832460008264011,27747218134252147839309,2535609513438380717716632736078,3783299521305122794240196153679,470287788290532664729211219,32616671994013257273685,470277161668759962972721494,67797605706495997883648211980384342362,309522645683378482124132699,24015571433298488652639064568369500,302266581756288517379789149,3723877189608053071708579172703,461828407236833154376339808,3763492480381354750471275680097,111948763490,37783526058004213338470,102286004584,25475914823453546451572389402186089,111950074218,309522645737421677652578669,2416724951802412891149093212526,3525797111177821447951515521391,3723878399419406515654096589169,32616672055589132177781,46773449806549502104435078530350984275945695023482,297430878405763610013012349,2535592586705838537843216519550,2535592586705838537842948084096,2436495720376259463441191571841,37634654943360616010116,114094805381,309522645683349892941975943,696981374102783336584288512231770889916809,302266581756288516842918284,37192960000856571285903,309522645611314291016176016,37193104116044647141781,36602664210315653419415,25475914766626949163754738743677337,23041728504950476403144989771960731,30830530399284500837764638853992860,3109780340941191454815375233437,3773395991840173693417729036702,70456386216624323759461067773664432546,111946928547,115170382244,94768239013,461828554846790351815905703,30992789678531565930422283925426600,3783298311641415349487571767721,309520579431803470082380202,101210689965,479958604479581744309408175,400169500385016218778800560,70457359891139638563532955323616924083,110873776564,115168022965,3733781910583005487027845075382,696982703574227489305465605738508566008247,308312981777792938081489336,2535607095586705433272448356793,3733752895034952956850416652730,455783925748717205942374844,2416735828444972180940004954557,114097164735,37635771961429442105794,2047375332365407694500056957029573159162307,253228318989209752806616308309103350217,696978715322273227601225813210044405649866,691534197451419366315262964140858274222540,3723877189608053071699988222413,3723878398533908723922275439055,3723878398533908688737902825937,116242878930,30830530399284500837764638585557459,3733780710070000138483015848404,1862074615562820714623477649877,3763492480676610742045980365270,2416716485631858351272060948952,2436495720376259463445486866905,30506011840789780536692826153062874,37635645825446913348060,25962752021863695313052498836361694,2535607095586705459660727423455,102821302752,696982703330828645146361929322973008728548,2080014525801965732134944946546010033033702,31289353326164871647719,2069166696128345225447508863902661367042537,213351479155282403686396023352931914223,3763492480381300654491941310961,3763492480381300689674971222514,30506011840789780536712618435154419,111947452916,3179160593728676871368181158390,3723985993964926174641589588471,162184964378319173067663356096038965752,113021063673,86177518074,3763492480381408776077034000891,3109852885197285618142229107196,257528946742000473762337278,305885979580639835958940159]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1220955248487037688254441540021327769717074170765081520395325297916695034199390750842302443593410269395010085132941081534708780256285576751374979058926347980723151644055297005843292602629855124012519720163493272420413425857883001253870070306003115458090911284379684129360197984377408126606621222180119223159895503064600099805588416470487871478473763807332713405167421860987577809506148779125672456625434705606032268329947970661054641764201194732315274614481659140543455077964200768605734149754181908799892338985383941137195463777319197956334570007865063759971210308834508091154023027891579566479293425363273900393326526520039974200831218341183690154068349412990425700271739085305030068003808190687169549358339907992615036006803114468578264271780084790993511622926754006883444832262717872283420941037024041327678920492124542064574056541501752876141689116767116930685915007501672879912317941934269145921780182661806457686731279946287726394832298750186732096879141063312379356317785959187604885950993126679589977956827359520843249006285534420877291196242258208829256301424703113048575391927261905979844862587570245961575171912004461535729596981389006161561452994130466211225918382894049906790228151399212314394576140200496719946934038735045791433115472248505412664238638909396883814453669247431206027596663103485639199691034913109926401220255464537805409311248693266238830420877646807858688598087737332102800303123532820665086484579756824882992186006783850625247799343233596973665649572248898363875248241206893955876098683999627258649153068280446537738678185718213740727584501005365749732710372388686934567555476812713121865638433239082372704770724471650211339882431797303462687388214344959269349412910593973116216355056606018782619897198323163696210681857585224694773557261584425292947903883278688553998492674128826627858722895464926589583302542096650033580780896897893701118330669700537349804573842962684614287631484303606296582529217457643514853546238587338873970130218468813992170955696028535029667468713048435433853339688502054246690295801449522770351645605469755436560885065738309530981331253874239690219997965145340016413132043433122255720883201625938732123874039745372645432597365968742172271326310897777062944795006821064052451629050294977903508667105423329166137036738456446591504134088241924319210451630404600686465612804020102865320847620425563711995824944639697155265704144015488413608008549505668445086198094294175057947538696180747934893118860204319891671345126219719365769161837465779806874315043588394176180150384258983549211924329422164486071164932662214967281136117544847932860195644381674301145383113973715733126290151386800793883890085742710747451622717307859742159542087303699875972468704867630146214137862427054531005415725431095311717190897082586889735784632396235995778523533334787422267862173386318240590502363371845401652716119265064844793663023649511105465867981185129662223158804287030076372555499088251684986831376241371023595812121627243460565701493581557022000626303006810498195843562510962175219234280510855726098213151264207448249851564487135694628835927405830581179114618729212609034259841103505671121948652466128768419798743542094505970462702379799149714929456093344619158515537328722347865259050396718720903034914460583771880573670547131256937548274865261277089866972834663867256408576545406633329895691652919918153975323405839546191452770007783547993339971366096482653859777774415003328345486893734473220728143890591523699272656210600847229748215799090183591221393812381755316804566535562338770947186765291028575103052547955991130904182149359016114862754821715398613685949474483088086421695377571861436919650857215103121095616589928271014875018930565496762428912596063260277478239388475072209331073950169349529557172491786485174762912956896493922066628216583700030440855928527434797096390867164873623158647979574076067856261775690322405544276745706188954114132302994590648237159000462162441245122863556536312177418103491864015518268087051583178524056740821246460981924140897313304792803031265297310851759234664942871409096877459377256272741733443304705891662885687453139502853691137200713812303369918928043198378336625595767315195505105946736411598807234769744896131085829437364588558909733642437821853764562845460743106364105602057628265564598918534260438044552857945511542457892866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [305885979562621034839183872,114094019073,113020539394,110873252355,25962752060549764298607203038302724,295005647186089369313841669,20528274693986792055417305246896646,25962752021863695240977312612127239,109799772680,30506011840789780320504639868670473,2416716485041508486718147039754,1822468994867658184605565194763,24015403004543193405155310282773006,3723878399419406482655862362639,3723878398533908730519345533456,2773151323824055724554484060689,116241764882,30506011840787714231125196656087571,305895129976429694563029525,19960278086147424687431953821438488,34831632655246777520666,111949287963,2416744296976998214634350711324,156867484428278604078075700368811659808,696981374102783355927101626065837685215785,83086648750900355681845256572353122859,489630011036498777707057717,3723878399124258614864468775480,70456386216624325530816945786311742012,9317956058027188911068416241286539404453251273538647953984,32470161148251430588994,99063206467,1377629194593440915545604265296652741775940,2047375332365407684828060050160025454383688,84415795448678549124518348053125009993,454574999821002989960434251,379620269776376397172642381,36602447773617727246927,37192743583977506771537,37192743713720954688084,3783299521304906568672933286485,10304662526724177974439851060400726,84415795418924466409405199440967668312,696982703330828660867710300640776039666269,304674690433802035743035998,696981374102783361978372380764608531010144,116241961569,696978714916565614411619260651752140182123,696981374021574484519590694426090201551486,295011108088938300936131202,33649779844097590301316,35420667275173707649670,36601258895891119215240,20284846164662158320711406885868171,23909718829193849737869,696981373615926245292694270235690526577294,34684040540910610682512,33059484033738884518546,32321614270791040504468,3783299521305050712447506158229,25962752021863695295038104890938006,3763492480381300700669818606231,680645826567375713745676341840716476748440,25962752079892577412450068075025049,37191554706249824998043,3793203037191682791817545257630,3763492480676610709047746138783,32026394321216353145505,37486702611429177889443,3763492480381246595901639004836,459410703171527897864082086,295010370147117757173961383,25962752021863695313052498836492969,25962752021863695295038104085500586,210648890653721316754821061723883649447436300705293005856706859710,680637185043761743939122031412482794525375,30506011840789780536690616122512067,1125473186451626877995780006771354576774523099680019150,24015412928616427339378711030010575,304684728561435151883965136,33060384698677232177874,3773396000105323967916474634963,696981374021653709050014098948264025002710,25962752094399687247816819125555928,307100071101152816676704986,290173043338979383544615643,37635807906642369123037,33945864616749645894366,270832296512713941435519711,291385511383846913747129056,2505877187106718511123523179237,3763492480381408751883483222759,85080409446555291025279223808734008040,85080734133499024581226028607584113394,32174472690159508329203,34535655962384952005364,31583672463447323906805,29517817253581004346102,305895277261993566332424951,406215605132538870822867704,360275537912893099765469945,442483380261475680100225786,355439244482743809409618683,2505817944724565500779637281532,257528946796054668970463997,297423793973223807016080127,3783298311641415378067088446208,30911660032861337989466484223644418,35049271596843900279592537636475651,493256788495342665231176454,493257378863210619048628999,4278463442890525758129441542920,4090253029095270880087980479242,4090301396164705704361229619980,4248735956100614165207198208782,4129886453165805148516367045392,113023030033,105504936722,475112864947218479671546644,475123491568991181428036374,106578547479,479956833592163865285169945,484794898125908214825685787,34536232493501704016668,34536232493499556533021,34536232493498482463518,34536232493503851500319,34536232493498478465824,34536232493498482725665,4215848693054018338,34536232493505998983971,34536232493498478334756,34536232493498480694053,282922292578601187304149798,282920816730988899482604327,307101694414609308857602856,282920816586820934847566634,282921702282790828598367019,290176732940004500411257644,299848139496921533809169197,304683842775380050508124974,282920816586803342661260079,282920816586759362195493680,30255578934535570723633,34682797512225863111474,347484333773621,36602663928806581244726,32470161148247404024632,2476171464820122279044031419196,9817716331555491812103613364081471,2505892906980683546669371757376,295012731564541987458782017,33945864616756088640326,2505892906980809614469024879431,256316183369037590762754889,388084079742198385351594826,302264220284781501363098443,2505873561363520463010705937228,30506962616218127946426125511299918,307100217017576215792096079,3819512132756706129,2416735833167861145145346495314,763345239154424281661693725914047674535341556850955093,26043881732822558899625518589285207,20447046011897116604632826269274969,308312981777792936201655130,3763492480381300689674971222875,155536227557618552229553465743431439196,291386101679666069619839838,249913038346299138246847887147439756129,295011698492852656843920230,460619628919076135833965415,696981374102832883205835612903788915725162,1377629194593401295419422526826369738511214,35569592490168375710576,19148912353176656261485665282659186,207959150584452423773197174,37635879973032500040568,11374741342903265904642054131133418839661319034,2436525944407211570107343934331,162184964348604980624268238839980659581,2060145019929785945975989375870,295012731564508993519981439,2456291877425353621063954338688,2179001772729533281170834887553,2525701157125455092847168197506,411048357058066173695497092,290175256011325970941252486,1388519560130853821529954436256943968490375,696981374102783355927101626065837685740424,3486308759976618446889656783753,16950613574683404086865992612748328347095569290,2535592586705838537851002164107,83315049540807017343475764127626766108254620750736,625367261009063525255533205211560501327004936663739599424392991633,34388838702500582396818,11419293828651806597939565698497329610992620437,28883300214535773545715035251446678,443691420259010822885675927,2535573241531253212169137591192,3723878398533656513547049145241,24015571418791378763220315990954908,2416745504574418062178744144797,2228558059927122110506181628831,307092543226093552830649250,3763492480381300674281539539877,279289906678997778231399335,270832296566757136963965864,36306615475246240863146,37783490024808610927532,10304672454428764718536550725424045,299847992139194520522986414,299847992103104139846980527,309522350535433726526886832,305890702469599640033039281,2337458098201018016701543388082,168166490379153499568087575219468211125,3109858921414632362678089487286,19148892559436573398894741836927927,357857391305911442713318329,9612937585880030404177053209725538007038655396531092526017,2052667653387236356515124800078343146804168,83086567542033778560863185592665510860,25962752021863400093065538874381261,2495978505300808042925529109457,309518217924197287228904403,4107742508908418004,2278081712621663925529324229589,295011108088942715088802776,85080896432399607344587011642351162330,270832296512590794254160859,45677323562231731524274072920384882694458347557852,20447016297717809020825645296260061,309522645467177120492655582,37045314008291889779680,295012731672674566862410721,32911838036754411623394,2337507670653596706381431477220,295010370201160965587342309,2228552016921805888008971621351,309522645467177110828192745,303472260534549017392714731,5709682307679990442941291343284903423822795767,1747775317402372344328459111946112991106046,46773717464515146484861949418961424386215718196223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 181702946173390367952162790668129851362978392795838978790634567066813764777144752384230289583191615677896518217190928737328052482904074488365796999454255909205809407698392121146921597056302324370980357025799421848034992148808310671369932902090272203858549572085618273853759991474057822751263136172075221780287904042029861893937821714733519425890967792334128383478477051419764726099404836155009647245720685760067411209089188882254637908685251909175089456211605009847490888092196907386581213771520702823564999362792940162867719556370987157910522642384254289720614540943052327186770309890112556028505498059522745430906620013456020941382585559960365850755166274428705398287010549727132668931573687502315128376966225156182508560541165811730007455972792181845384242214618442679618017572010265071645388454149196153205609364288374868458058850533819700123536675555214985999022671079871873166078959149991290201200049346538332599388656322617654803025400980533734464667269270312114530888323543111536120778315543057083249820135484545036196432422083178792607657439907273160113779454854305490310108546527496342178479038604748620122528324354662465529962726262935602497287439252599315551872472033014624480411277686600543570837359679455043674965707422411432327673566758535094941994842021720786336207223033459555092712975072227746744090407307893417418262798041941524082036752657658592875544485714374407757624171130124932754896891613471479335543870107034868583393685339715234850423912769536455453648049328556252199568463217876444414975970217230947321867130894228486374878992817272008266589426484005450758220775761253770960385766240499322780526795353218081109845018115394573661482538928735891663197722917543175324230106805945984989671479789541679272965494274359606600353410036615620076909753890796792284590458568656192458168164590628187362493348410249748008012555757530662895363111957505196462139244956693354407161421739826698407554013132669390258186785752202092727576844078727678063875248762165163527481564840437471821835391076004101949611157482579757004976319464212111082732446869497456832546734585834125183950922109909749465287822520727987718462145073038017327817049566649903141991935099176236553430239963708676136400984476523468416677385739452303408076463698583791699479358385115378500720472002968991440089327136235212699972495156985258099984491687259021897044097239780853039659942454225921021905726531638225047500674287274535187633568359557394210092153093878326582370598330416540090980895785597211791744608696954584016542224258275951609091418103069535293232284637718340102165437042531637162936886783823243092989803373280015783927885541162392228214860185164233662777319757550928221474131351705459365465198454673236121124603109241324553422560035398189287750617164552794099489790449834132324684350062950192736910010775574485317886932120645975460169985754991184290402739819283718406603353562822853194588443536429441077486163702738545685207581646889734999412487011229607744541864719683324455766569964098919760116765319317317759779975144045246212077289022547181761734976723014454269592968131109443031760241052736890416711197016898745354438656168920254638817482869834702883677294532379308763407534963977781637283431448985898972247437354332573314268752584209470846819866555794341197794365916651232452301888903877725766309322416306100015019909840747970265998824690983796491564055359679948475705377436319427811450678037316674472182277530111861064445918563852181746381990517514738961034897322925543993952128958564943563663737730855858446373330817739603190794653456700706849605512868235620704470246323007931711931745135147619797979776708625881240249393952032141888275745024023321295236434458093906454302904111376539312295988741969299059652010744616777034174565531279369401571467715674728742306439630055029360705071172581787196513848757476708415625237720382689776513057352)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1350403944430539332438731522341208832807940,2387033729982698209565729756165,282918749740786172140426246,20122378881261805460403184486061063,36454369571811616822281,34831632655242214118411,3179184781248089192591434486798,297428959638095568348845077,2535592586705766480249178592281,35569592465992276481051,295010370201167567220511772,309522645467170511610942495,25962752060549764262578405214032929,35569087794527936713768,3109856503562993133419739550761,286549217611329494784152618,290167581445112009000784939,25962752079892577412441265270199343,1252388663348245354536776081923182505956402,19959772940112653781115855713047603,259947093583189105867265077,276876482852898333780481078,9612973513974780909763491410909780671424127598320796505143,9367738265731277411833979673708073549715410738048250156092,307098445373417249995461696,4143813095423579204,25962752060549764298607203038565445,168167626213903181131345639724951934024,3763488853161210035830299432011,25962742176372263129399068762051661,278086146560158352881685582,304676020545159103629890640,4129890079943263992403891164242,696982703330798934589699265315005591983193,257528946742000473762337883,170161711596501843242270540642640172124,3723877189608053051911195858014,309520579431856254428025952,36602664199287515419746,85080895838114635599865756829499790436,3763491271455481086042254513259,3109856504005751019983640269932,20771713137714582828477245588116591,28558900518836120726619945607926896,305895129976429699126924401,20528274693984430872211060702745714,195868859370638004830999668,305885979526585640750290037,2416735833167915194939288622198,305895130138592277502956663,2535609513438380717724418380920,24015403015424706445376282373133433,2505873561363520410233071080571,302264220284781517201020028,2278086547882454810214640325757,2515800053039407760213662438529,25962742176372263129407868882031747,34979170576848733148292,2941424122671004531685369844869,35049241881443712377145271124759686,275661652363574724636480647,275657520292902210743571592,84415795567531677508404396564602950794,2317690957584861546276592424076,1388508924521857201070836994560164972958864,36159653829664943248530,295005647204103770776638611,295010370201167567222084756,74445774203715786664649797383481398424,960849642111876933478133627627552865785847847724455093,2505882018383210803498817295542,257528356446190115056555191,33797732162838648165564,357850307612056555664676034,3723878398533872664338930373829,37783490022612004639944,22717170344465970757331703403484362,2268154009510857614275298366668,305893801954967166497821902,25962752021863400147132925269546191,24015373314535170207209913720804562,3723878398533818623342425707787,3138925056326713173724117194342612265798562028425484375319,696981374021653723560518189300762537137433,2387037360597530185138375431495,3451291181373095119806824993674581766683612281711517831771749442950476,3723878398533602450560311924045,17850273567760401094982950271292751,3644650234838800546445638767953,305895277099934348488611154,34536358631675202606420,475123491568997776618755414,196735561181581219042491285537764316504,3723878398533818590357076350298,3644784427818549221708359275869,33797822254624552359263,276871759909884328860095840,295005647150023189973276002,10142403264407387631154403240318310,25111398735055583297370950691739845554785293280562130534471026,22717170368644487329768272528840052,92085665628290556135670467948281781058768410219906,299847400960540079474611588,754365772826956235863412671509984633949993126528325034,36602663981589582615980,213351479155282402505389974711704524209,299840317068524611945895346,304676020346983128644851124,307093871986212386994329014,22717170333583424771511195684869560,2386996253282290156061313078715,3882326258719940343936451810749,35422018535405181605311,2297888753102746234897924625857,299846662153929443692811714,36602375751210209678787,272040779520379029367166405,270824768637645866464056774,37488323869908681135559,37488324131594596029898,307089591747032948176328139,307104349916928658944431564,3927605124642084301,291386101481408728894674382,35421856282648058959311,308311653558191823258097105,37340443892473248224722,305893211515041618639328723,31436639006588096058838,35569556421802632582615,195867531151017104168326616,2436557383562918052652147774937,459410703171512495842432474,276876482798848542256010715,2535609513881102575493447620060,454574999820965605759784413,10385831803403870950976639739401694,10142403264408715382376749642061279,3525793483957514632296224036320,3723877189607999037300553324001,4090256657200985375872209491428,84415876746687694719104620514742605285,8600633083084024112648552952436198,19797969280835568923860868998010343,10304702164991478743359784409109992,20608176124192823071773857920718313,9087618921352024811390322480584170,10304702164991035931339861804750315,84415876746671973370733302711711667692,85080409535713575534448336886492698093,249923746626636680276808656936198346222,84416120135610193864954839932163855855,80427868191265308566993721445680715248,85080734143412215417198796830121137649,70456386216586847059251190246918002162,696981374102783355927101626057038639699443,93181791801851533230707890896156936105189513041396,1137445807864647083870656279453923267145172274601891317,305890702577699229794440694,2773168248785530329362929554935,2416744297419774144188359546360,5709671416650406791040807536877809832194741753,2535607095586705494857716995578,308312981777799533271422459,85075865770822369042751486915555169788,696982703249431572997200601909908598986239]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 109468116918626247628027448431891858737672106001201843313257233230223273999305868143461296577082774561847355872362929273910623204505380462688570195128421350168692843624493178948929950980955609287854796848122837696244954261439956260690470881145104467817530389229246240620189530722328024631984182546955055395398869751963358369171777148152830852614142788903939298847754687088497761263786777732814371220835512144537183380919972905182149111006504299244845419363586627612034531520819248171503324288939541555441025928726098464823303181157274422031621399406509208638393416730373879087811765677278027868609636194504907521808190154402203676037288681342159977933990196674399885516748783835785201424325334362400642051949931936191989585738528420348548769037352044957980033128777982256914559232908193264716210899889694583250137241002117349140325729033434010264831927201875667533406633103908881571712133215736811138943653476828829012199325884807228692348521979113269279474298058770055877387835556487815716158726983549709678528086529178794415853883819453739197190440784649392171717637649435665064621895807673069514685872195058026292442363519454188385251669326016983011096876347351109099478700948938158594947250927775147877507101413157912688697975332362051021998058471036058539547792006551188304560917097376391132022837961736567335264012581250028031115585797953677742264559957685184733593898697713906923433702515176689545764877677033101997349141131738283925789958848875769212398283619307293063975456621965549641534673368110071170682759692288591694127567274467643395405841528346716441478157800689815790675933901809529635521600340968818004310590735579959502238951410527681993330747038041050088971217376560038585885426028003463673317716065547899705129737767963466535630412795010639407687432270688611658629661973647269867076126947095096764278292845359620700920326819380159879655212627921586616139809340722504531366817265179358088358781502691828061565662111112500548598848697845120701939427685306509038724172373595313058266739316080234431155774820601948632275462170470890062594395620036414158427877229616607142256618770562262818478360971526887034203950561945057959032677220861190563500363134508643372725735195032194039782826601125856994010950835353499187425776870976063088785188076434691522661382334906753906282605249852304370147722358794318683613483448076802399928033594939283950828447400558660887620920477662781765120135720504343946621296375981929390862763822444473886323627268797316977145772849090097618387141864222868294291157782948119524157041725740439991753101442787790689368897128134298163060282225874602731808979319894099173244005203742463713328837117714214445421254019741114007236117215100354760777496369273365072682187825460837006379839750246779445600516181527023922022431964994731702211735905534574465969045309152048778200248131619962573771670031929588636024176112716762857013277837082505947826647955694203816999093746297681749135808249439494625812853137006243974776869246311076191667249734149415520594840904283191022144387344131752895106741113471727033016026918990313142710957723352553161663719973041672408071476495688348400283246857816761810423006889766491284925244952022697747657452542192895521187706863479515842942664706648182671521867757893507413804472729952674742655599732719675385463205306063556125263066052352834330500501462767643481964257797698130429468230652966171437759062974371451373983462360847804295253949073914844471659389292116093267927274255771567724444468592960152503807074637474591510693342550897705601435096125487599522787665023199982464422012167124460234753706772)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [85080896392752877563080789304779511296,3179184782133857213492353766916,696982703574187846202461666431055875577350,217632031421548735164454407,37488107697126567351819,37191734672094975071757,2080014525801965732132583763304575209903630,155537525889341641283155821569075811858,37488252056408372057619,461847149182795861154797077,3109912127876279968501304202775,276877515834509061624370712,35420847241015636301337,307092543171918399801234970,37340497948865331533339,249914336579042632531460572692985714205,272040926085408733606450718,10304702164991035156725125017769503,11240773498951409667681815389749796828303070756,170161711596495797875590888739406878248,20528136026566143903664188363806252,37340732067853147477550,430393531643407235837728306,305894244640800547561444916,19797890041790804217986280237176375,265991427046897935565854265,17850550900179861893186884204631611,19148912353176656261492264768345661,295010370147117765495494206,2525695110135119790055116445247,2109668667901276741984461395521,309522645611314299606603330,3783299521305050719057461843524,37340209683300512241222,305892768648965311202563665,1388508924521857201070837084632157520369234,285340734711847580704872019,36602663981590121453141,308308849382854663074551382,3763488852275622205095306237527,309522645611292308568741464,3763492480381246611295070230105,2436525943521749829174854391386,276871169560024181851690587,305892916078840100493891166,309522350283243135798515295,305885979580635433348994656,25962752096817538851017276697384545,270826097595949486737200739,2387033729982698209564119111268,20771693310119853244839845563962982,2505873560772918304522170799720,33650104048291151484521,275666374730057602871629418,16771401888260292465008200579203912894803908208,32322569069099636364913,37488252021223999968887,2387033729982662174168150742649,22433835080338885351035,3179155757435102593695609919103,22433835009961551173249,270825948076193338073519746,163512407106055497606972960848680130179,290175847388020042164213381,696967412583903371714232239643079863735946,308312981777786339131889292,160191122404448840477079314320279082645,291385954105731089848112792,2832519253416520878227651761818,2535609513438380717723344639643,2535592584787088904016773519004,85080734143406172115689785660422919839,85080896432393562271902303833058973346,20527908196026019966970600576489123,2505817944576991548189960869540,20528056748832210384516832245716686,299847992103141523242325711,309522350085040771729626833,28272963877838476389481663369233164441626401025010606669578490398943188720,74445774203719413442108641271005517553,276871759909884336914470642,25962752021863695240961919449339635,2416716485631804297076852037364,2535607095586705494845100037877,2525699947904541684425098729206,272041074794409176534128375,3842681952546502449131768649464,309522645521213707139389316,3723878398533368230394339825549,309522350535468914121021327,305895130102515090966091665,4278471909355921905637561997203,309522350535444721643165588,691534194205847541662525761989232958838709,6277844106613027658941639489670838595210427346358595065790,459410260377623521054332864,309522350427345129734838210,139590177919436654624849254991234444822585609557956,2505882025615091082925696227270,309522349724715414117586888,2525699946428766116524559079370,2337458098053444077306006509516,2228558062141019636326159914957,2495970041049237317456345569231,2179039251643928925887216883664,25962752060549764298607201159256017,168167626213910435128985185269029705683,1792746345404518699062519863253,291385953727318742602651607,307093872184388361979369433,51428221700627342167767622157634929984091015784389500893894655]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20018512447559499325641730224411276589991358373620495770648188030672468936207661395454213399217732681784890868653121061796338322918139359636717534151294229071040152461102603974735484914003788822918118156169872495231781112745109730098117487745232236621551535521626531063316342124825714868297853259939350901376639166466389823771525297723207536458557163304221220620483276738073341527547127706114313567305823910070685554764638325844939189875029515717887301254064903995494622409653057274977236107773167851884158193710618152757321890612449951020039772867060625172478861321628466113702674626479928748923457773784648702933014647452155673441733185781325622746068783222017277855648584959967696210693330102785977742319972758230075980871937394698544226236945281599723979664529949086573002537599006994235577948543517111731085923871111389356053565562500603500011814394252635152702788194264127830457310105563667825098026445695327127383188802768541642913301914478231300126767880917868607399836545145810806446214409244805165730892825994125081201316879867923626439948714220229148206216604641702491978261247189816033267318904231748603131673218115546716795606320843565728738901582527964987557598472930888588605057730592131624173358606826393546882076114039909921274643464680415253098708840626542042704445611513419827752304506728425744798248517705416976262422476179748952697621640159109451807709898090165429197187532409377181957990283640101205917871554888187740456890564831815519334474646546298236594739380045326754922807354515338478049113105571183960870455075457937160327641781430269984067249756699276044634029407639852662251897601987941890705024279613523967419084413587922656907984577964841354567551107957766231977003937117832400053587290092008748319222523843038887549077853090219137569486137466866236492850853504533448686634676022011490442693149765995097911085306323207273682938334761300622079664740410379248789061492370185388866086640224252525285363713135878908291244068415094751218998493368802930701108487585553700821689556016505194592942598759415689375194062085576953941455257050725471672106122648910365225387098286690806596355226710261714595642956330017074436763404847723924587732834280131456713625784004388770714666154222168224370371087635036280087297193574931071188445988711902084115547124215904882041878020747104359140067766651327722115689207256856424048856876427729387239362515624980557070205568873067743032834553987041494149551363472919677667140660911073407540165574526651703373513748287206392503737127103219460433843288330876807717354841743152056557974388787884080832541122656681039891606320590511775855557571308335541436285258415319706457938375240154353533544951381040233986622225180289611132310142936636263289600942433064269883934217747251240100824430239241763728904768885699967003106653801771885112958200844568630340894160137223690864004325460567288364379394911026723736129952985961490048707685521840668341626676960961961829884568377156898772343755116326600144944540759637240683814571437540540393946170905494785689329241004026141013986716531250300205744784793160524148107169580556080377212657922076254219749447281044673775629775789426131475419831820859873750813025219050971104544789242073186285654639059404576399142559226892671568524943423649169969465369082102266814856779240248074910599014632210959812260100415162824)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [17850679645947489401656219202361348,295011698492852656839759877,29856974723800339592247008747100167,3723878398533872686337485445129,3644650234838854613822638233611,309522645737417289002293260,3109815400085126236027799541773,127329805598196113325053782345310508712524747990968280152409327009385443037411654456514576,1611772690796739544946032941668494523766803,4169507788863406813614908381204,2535592586705838537842411214869,15543189181647617969448667740904782796752153772479075777910344761088167233938388031525,2505890487653160537771072034855,3723878398533530359980925163599,3109849250008075445639591139408,2080014525801965701904715870424972638722131,3525783811222792113366019250260,30505942506474107692912768907483223,3783299521305104727055732283481,2505890487653232736102598318171,2436495720228649482054496196701,284124281611710407660214367,15543189159936048989874729290100945018277143215384458021633170949068600988399197886563,43401632309915358124653450178296273117853702608071812763444293829017081956,42959920543720762042257625803110543488896831633852908023913892278693927013,45058051433145093433637791585242982472279487921449560339695105036793124966,43732916134561305186450318459685793585408874998792846121103900385823660135,44285055842304550289445098928667955621604963716566477045516902323727603816,42959920543720762042257625803110766734734350793909762826925697672758138985,43401632309915358124653450178296496363691221768128667566456099223081293930,45168479374693742454236747679039191633681186504947431721565900030309701739,15543189159936048989874729290199036705514151523037686400942072634356878500510388328558,1897361958000005980209317540325466204093184377087852023441233782314707421118830703,43401632309915358124653450178296496363691465087719269186519891195745769584,15543189159936048989874729290199072627763341564994515597496761029248617351191214626929,127329805598196113325053782349127452497172299081903781111794170796293878945949293488576626,70000300908837122985653224016717546485149558879458306409576017151929229088195734361521798117570320499,2387033736918908172859996248180,302264220284781502168406135,37340209683285479626873,295009779797226828402890875,2337458098053444064111866976380,127329805598196113325053782349529236012175028261728325869060927827747897406180243804461182,2436487257009934314915255261389,56377825827973983312146,249913038346299138246847887142071048500,3723877189607782855722345994551,290168910709783553533024569,18985939935833300258913360785447226,299840317266700586930936124,24015492194255641885658020816918845,305892768648934522192632129,9817805463238320359483404221978947,15543189159936048989874729290100945018276830972282577201877918737912058393387298134417,28272963877840083425620605674784426556041223427285305795792134152309938601,308312981921908126154987946,2109703727635435256167126374828,696978715322273227601225777172449145657773,2139382853850607218198875576750,2228553225847157128277437028783,31732093114755835894192,2535609513881012426525422098865,25475914804108372118465889325881778,102809329023408596227122064296600597825996130395948997796543546571845598810582433996430717768876366260,308310915688428876219193781,127329805598196113325053782349127746769247797198626149708840677851937473007980513455184310,257528946742000473761552823,227305210955793597484276152,2337507670653596743769121790393,696981374102753636903678039636835883293116,696981374102753636903678039636835883817405,297428959638095574791592382,2337507670653596706383847397823,37635645818847963879872,127329805598196113325053782348324228686301963899364896766096478157597193102831720390138305,37193103907133142899139,33059303885337755949510,3763492480381408787072150280650,162181069650534072436592214287120603597,89162127103060928334372557781769050996513261689300,5709671416650406949516481134643069220587444693,127329805598196113325053782349730446639501852587219800419906167448365833334206273966774758,2278081712621916259049852312039,696967412583883564673603673563082477541864,909319564822233763094545066502397210270192,2416744297419774144190507031025,227305063381841007807863282,85080734143402544896157597950016788979,19148892559435687901028250472880631,10304702164991035156720726702823928,11062416538025867517096202653184007224491252219,31436548934595548846589,15543189159936048989874729290566901496798597005169943855046529563309268825936332036607]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 273012731264284167346529767490463641209018961148478135551196055250744204033452409419645988434815060878532716455723315293712150453810932436605946354643143163101887778594930717269899370731179362391991383651446282296969283202184994755992498268202851042700316034550956354694427718106794460460551664789036059137496637756836674532078784662738204630658913702269157077376312269694813433767186725484540132670684668910097367172489487804051075260458401696474667758682232119849769917460077585368633731003070495801755873152622630082946091919818857010887731719905674503022985801633999504940751048037186470682976766894515262108602654119857379469192269698607692760439671454191412735664928877720853127396311989003916506350624373337340601322429468065603200084612113556515506241351104585750952331846589556985728107449424918443944073469897420975027456178583098632419307099392829678944250395733194398620636474636117898587595100458971030491300704788630684501691810217807446733478721200602533679469498718956188836608629695167408607618087687879491221059772682926625875406366183671964160898703882495465587290391540623110741816478537523666817126423295519759000108061529485360392021018671471681332122094174406021185621660734420810435329926187255217348835764112107964467714338162119698078333393813848989671611538101607559855182956905808359134135596216407749174104500890527214800873972877895140713498149500839557389027329037836935933001452563252865986773948617592179190675218340257072581606273703453988260272646620893093350752113214802046358341710593021664738977118519861329270976719134487796535400288243219664581008061110470003272495376753989598277832581579403222287085196602696655949093267653165968363160663060690869862671950770464638527253771411648689238259203376603516890602265083310027627966526524973422333322504938552650166475224029308997146651511884557621646484220181379283465175517187860620662975108402725502757918212786765161549998720450844813015439992038774155724061907446783163820943150161757776957483695352034108626382280842184204271909848634600964150119815288134298406633759063404268542028014383128621536331262256627298401134388361476415052666425951191579484081624109164184724492084967850431978964649896621288580875249354702901774378457305098012447851795280686408950036254575156589375500024522405674606414854695049406850449874342780468582182676290032336907018260697335843902141770557604672756835741146315116724830382623224559530901883631516416720903704214878668821752796133200281479777432798884162878066284495032755215114775920672970577573273572735951213540841145464674398893257659017877680786414161198468525053915974177135221133988436504624736390280700246796469584602779937149199151843409900005082976938013612973866557750107314678774118041874169662945723661795342540303857622043725404154779010258439527173061282766322166816404506186078608495063481382145579508598946984894671435250565350155512087924984642557457141803800488502639853133857397941178577181668030389484834932460197367863515533719435833110414383420115458987697014427335639137854502753164989355105572107904218452528478150421194366590078025942753154661139023778712258345198899013499129427055544781272712132020903026360961911780576035350552052464048573460630126236583511667304657982736080583534533873639905660)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [252571494337902819915676777259990653456,199496669847150021969123857,24015472387221949565587707439225362,31436548886215157979674,2337507670653596726175056697883,252573441568105699873661650736127023645,19554580365589978441675992270576158,139218781199998666204364634943507388860629687999013,102809329023408596227122064296600597832579153035062289233283907202289062249740327023692369988130380328,703349849344739359238022529322507889552397521478078114724839367003233956620184091902665255645437363427881,152879475506346173650595855182059477550,20122586822542685313593388487678513,72450228210301701258760147431847205427,127329805953917554529277415464259225659383965298351149369051041620538068029132988272843324,9817716331555491848132410383047230,1393956766030518872747708407725866975697474,2535592584787088897419703753283,2337507665930563710560560650821,2773165838165591290529465539143,37635303532075701672522,309522645521220304209156683,28272963877833856540699102087466701452933401422200532259191225830073145933,28272963877841087761898267543706640282348936653911882172663248397832002126,28272963877838677354831879058293327339210424910008098868172574208579050063,28272963877839882558365073300999983810779680781959990520417911303205526096,37340155633507915405905,305885979562621032960137810,305885979580635435764914771,282921849910683259711134292,309522645737428272843037269,33208012896797813873238,34831578539479455078999,1238086334215693915647080962648,308310325320560923475384921,499298908349729660140624474,259946208121448173377919579,2535609513881066546688106076764,461828407164722774384024157,291385805793076000358275678,285340291827831633759869535,425564321925098646422985312,1257898213499882300444222691937,24015571433298488598595866087037538,10304662518261697237137446837459555,3723869934872273547237672098405,10304672454427731124352693495110246,10385792179652536075982462998846055,10142413177599551355144972179085928,10142403264405468647333385704086122,10304702158946406058651975116921451,10142413171556249846133802480867948,1897361958000005980209317540295525514926370968296213037338613127186530565599042157,84416120105873029470470410794578516590,253908023169185266345754480522927446639,83086648671663730686843616574586755696,83086648671663730686843616574586231409,1897361958000005980209317540364380876502813680255732803651081630416742598398122612,680645826567266807663659079829286663756405,17039816640556232254009918674562183241630751350,127329805598196113325053782348323689185010931246528867289130133568547831266233245115816569,57422600641819804289975227552656998134821063272625935799476896920558701115191458736816844972041242731024000785018,37635591797640520964731,11240925980012690981032057377771223501278845565,85079029856433517054833878403169950334,15543189159936048989874729290714059983395202313530762584330761957615256347893209995903,15543189159936048989874729290738579912048565989650854543445577080951662828456899713664,31879811224315297176193,124961712133650364943930158382560975498,3525783811222792113367361428107,3179155757435102593695609002636,4468072241212070542,29856974733472189105285962174601872,2476177510334555939558418127505,309519988901836724861180562,308312391463996776758844051,35420342837857370806933,37488252056408374024855,291386101481408729969040025,19797979183146072394007623774640794,290173043338972786474850971,20690415101969077589014306567625373,309522350427358332196887199,3109852884902137712962876283552,3654553748068741149434301127329,2495973668416937963691418983074,25962128096456822802554303682222755,291384920349360462299765412,1897366487754289646948927413148910291484910492148731958921893203654457985843829417,80427868191265308566957683848541903532,20446778557612594255219891671800494,249913362983719222503246424401524431537,3723878398533872721526152501939,303474179122051077823404724,295011107998866309462497973,276871759909884330202274487,167502200929530090801243688399400016569,70455412472758985807693058785398692538,24502408619624691962260516243970749,15543189159936048989874729289806681928457003463298911264430542697783481242047656106687,2525695110135119783458046679744,127329805598196113325053782342096338357919772371344681078215005780242278533039173069380289,3783299521305122776650426030789,24339961177118580614634365438302918,33507798548936882687172607150037709,20528145936132415702536827461835470,195867531169035900183648975,20121408169417104126361673997261521,2297888753102746234881818401490,252573441607618231214372233678394137299,696981372398872730349841765408486441130709,25475964284228668315058909844970198,37192959791947214527192,2535607095586705468465411955417,824296065422340786608124412473204543057737476529741479370477891939776394740429172751625645692258825214683,2416744297419774144186211932892,842214023359763220292583950717752097444488423069497257476793130254413789626848134788236221446851987184350,102809329023408596227122064296600597832579153035065283484718787396586646844294799825825100482365037280,19798008898543603658979932391250658,3723878398533872699523302988515,309522350373271147880815333,24339961226686310160317237124537062,168167626293144642125350187736642231016,2317695794469326133646864030441,1388507595374981163139843193452640500849390,276877220794718876200475375,297423793991242609478179568,2638525417590910309150088527893807184991656833244331463785327586307069109575785208,1377603936583727858307150904967196349799166,1393966072005287125094492336202654871329547,3451292826878363518943829188721106574132954358128331206324651008760592,11419293828650995014308597899972223746239142677,696978714186270075761916002881729138039577,170161873905285388529350077138212461423,1393966069733825599658112365022727877466999,28272990837777108800860307969503838842870957919162693171390729101178280913,295005647204108173386587090,1043089252366048535205188488435519779256738806386958120405245356037110880190512333881275816959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 28391548744616750387181369689178761304942932293158757712542296085978024957386249579502702517563362993902552511735970466283433424995487031061495885039089500167718140704070169954390921253325477807630573139323505688288870628661793829133918855975373981458968124393722774445085608866431930590719431008384530652611268308618260475647202527519277508273108487843396120094000819669050623898434389855940097712467376350642067789190984355813449840259824760121457708962259622878204829211166658463892996851549032203514964657425522060248522123748963929924375221838631580184611318663819921080369730676815896116280865898948242398581237946262346096271376046798880068134207684259978446897374466542606686396647772390873240852024552597883929282010453862154490174313648472891396428815473124973477252829535499627896819707216400044485750099600984700699587433061051744128718718121176725531914770941682496866894018791645103570147395384582165429071609357308011454298871017006281906619471016464880913235061925409714271905334078886912047099551942203556072068128357733447286229277714854265806193457805180981846166198471659193109030022395640096199110021654079988131716359583688000723394508251420977768502786726158938018371516429342640031861734106937663791388604630367007048152541109691275191186956706534238051366391305617749472594316255021952214714425556546108101630231436550036640254778830245641633925154183616084070814194164223627016694937536993810512548802703901573177471118807054388081664497553923795361910747585408010114214982756798617547477142583860738827076569094891754976669019152904781589269887303183750998465145842544602551035114957871631477994972054969638074094945052991820577549174210423399315740196694313206009622240412112557747176146467478158974432181219501871526912231915810878592103491986788405199988168556558734104941253106505458796801374881792842389615264290348151663623088816335622965134125561982745999420412234806521881006272130464261212816634341070951615983676566746749421851140962831234746040384335868918728835595870683234921727245914061443028390383940682224540310020028888469452631245620274956314119698303194352962766029784830292893351254138711081189789354808620055357095538442251841838652146166157978546879352156782458649533933538057713336939756641635911787465604630040719207919263956988726919074694524844307278971820019623870999237667573349636481128634528345938049959621298250781414126253709385408014898888071141662035931399843204601444013685844743925242839956103505508249115040171681709431673557153828079993849104134846049665320097081815199947089816355448449287396571196717180610918404029909145090014172181706991126294920248762084213993706397347582966445589548291643403723042824884794612496023098513597925436145404130290477245499292474313197587470438162701532952698360116355026759368397846511198207968745832536736762789813178719068597665231060972549884697076396259672813176219324791438266228776828412922842837844171866914135060443016626733025472989378804622707730023161989813561378841263911143727857195315403845212832036628510862167962945536412258688785455972999753024001700033326639049762372073695325973906460842390552931102285309884531794511082448683226302838113255918199225589496958827597471794948699579185606546258678047676787993729025543068925686185502254087737114290450372539861547667132567302527651259658070580161985915299203769576735092)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2436495720228595432262971628550,28272990837777108800860307969503838844864799912840066980746439691598797956,207956492793932798521285765,1388505601451738973671156834612279234763914,30506011840789042324550737940225163,2456354751309061566943063710862,425574947808184233476791496,114733454310287781233566183637665365503833002548427,10973186335972025013240638727025680236130835687,15543241089074096912336306215881467473343583347835260777138388607293023147364545699170,308309292104712417071177060,37783526051396674100617,15543241089070563164283564501155554461004814434760647850781075123613568785904848313774,1897361963742865600428973987658421987143285232553344126582818930370808668230753743,231611567839705273489864988727834715227451810614421843303011801223209908411856,309522645683385077314592210,15543241089070563164283564501155554461004457568392292653460656397981269223037838794205,170161873905285387496332415602447064542,1393966071600005363272201920476967062740455,1393966071032097900415764874395086840372718,573444380892236862288147634328999246882170191937839820885508745179853503705160152383247159508261294546431]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 612886820741757412102872593909498016608994553938944229374170820385719465966974001384099195257179065536269799754328469992167847575486802536077101164046617625856962842045706853845896155616076791312458847602417494284455286031048274615626279475135658874876932456688603945602042743316745793399050740901913660172625318720671574085259548442507770051172900076939480979091724023922943934626706019952882733410134869148590364740439348381169598332951578803195881278234203145829282974903692777139328703477669382000469053527780357460040918592668559762540454714783634112456453437720064406277578407400936498747736089777760257088677842743983759520955381473944825739892915630373655068161527540160662288941596613830573648740721684008111603392227145916690533358890654534620157419145855533012977872012213835774835605110106555376831363621541371066372809826536482610368800883184656719277980640566574326778169083295882892085053375733741145129930088279702645753594205883845544924574406288058117295069903011011573089175780978463700934937399085701469463106305707107453817045611730757362233575696624940127183915844330087367452864609178028151854381039917876681010570947324418295355962735019917881965407373420161412209888364138582466537347682429736979919136237791102058348625749736869334797566737353730032765956243413300689181883054976545928986613204385919289496948474965133579767990720544426528148973758921154933696243748701892552500250253680159018588062592872849076324861721502571587127056290503181677455297504316650357129186238685429593027679199624379742968335505760839342553145041441030450448738194389169920115459356709934422761500000293635986393447437983629067962970253373206358326274755547287544281737676325521832795179818639497639787426872977667362341096766475179590423890678876217542411930644576867805674067801491154493151521103726126069751639137396856285187944851631770213784043295545956236804757987531720502597989054734496120268675571777381485686477798287569149594846355228208076469802650336667188476408589980951818400122029740631089637756121235392135394612895734040356632768809190399961340607634566855442902595730207554942803291619837858458158647278759752176930353680899158773728781843994525546341558423062798246658854274408950283994286908054955789612349309853333363416372141015147567749275181381502993311414133250501695562906192309689088357476072868907427659064749327323572612096908528262389097886465201299471639760030648838250189882658786573829724093017640114921583036560213234220376018682403233757813101217730714393081995136461919704697558637065189528897090289733669382393819905338599977173245042154095889437906238724940717421759766789729341314930595323549320508721297132337535925540333559964467525098859882151083663518332309829668638040098581610297227612913077679977818421684002047307067921996613634662712294831049847910052672639001233798930522877762489533)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15543241089070563164283564501155554461004457546602257063873231103582298038605083287045,2535609513880724191750686416452,2357267557714295065875093495367,309522645467177119419145916,379619974628471217819819709,231612340943076657716685004549556292012400292553937076390381269248734170947468,164842445754396595098203792327119773681,231612340943076657716685004549556292012400293366005942374959875118891577352180,159525858289834770615742976080982876150,231612009659332651537471817670081600476522019999392687902490116471824873136127]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10317072953053864211720052015324034967691061302666848146137902073878389624357120779217601217088761121666055142303194816106868289087703243788982548699608202384612009102696242902809716930270593052190884455611967538984786666695376527973278258030281005051121896394237374216237825699056525363511995015891656048343880335743074456898405943780507909912444087767535707818590795101904890402485908742024639335416021044384150332498625604130015971576303020361496297245529410083067298565847267927764433745780221924556163755621601153120672657108194968745369959916207674606327556983121897759157347885694516359276954787763052877838636116988261257077764797093422116773590566708184456003321390710713037272597087984461947072093739848983759066522251114218332137239599632767578721976043222762991897711023401633192686659757389469374085444070500210400908157782338237228958592918005613676595807729118399675402299263397814772648736894199302330554759734056677018159629606201963880650130920271587644021917931857984842130424945614894598853886140999263270259573722390625803171519824778467647373158593934981490964051421776611955093609626828757532965703339911159646611278730224785097941769298381866347240637811702692628040161361875788876554151265129521480967890577814490625190050278049346590565520612407215215521494691851369740711071652668618692825535417424004158069117443596440620918144374455376701415290379772445007984988679918584783481186784569155427723236242759291671398816189384289160411173084416295111966338620087690477321731334650140697883387580830321841689772228627208120673449668340469463553690679051980785478003908968340321215871381802098627930089551545613029207772491850304785170236386354631982633501862780604209301171538799652791372099069381062026535401379922349509051454332555438922000665761159815501610783861779944707781702413855681968514974945795035911748900021311924208204916926911548976355945588357499978087672034835510049279114856043601187021558296217532503477750428241388914751926293395509101062662781275490739907961672179464851054615186644398753254609388078994688830973767964807779096239708573080406492152356558324395950729148227541771349593721564416002938829413141757343853910395341105545594204196019031679191395080479336209090124412225368274756256262394996925648538480893452403264630673381341296699992758711736305166391654727151646800263694167467110489750432520788952910207775378493445173096139504369927948880862799299302679408215839993777026099830230673252893315655617019301826035789575855193960731440408508544915563199624267679752472388924532428259611786063302335204838089190228266961347723641954139534214571297309035322602350395067036792414204033078650282688487854671900259916635183695149968380728232736056348572151870639767315058019410135884062584475996590171713555257051739927782724398407061470611135413948143375301740216884)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1897368297006344559593302694977364258096300573206869646132475260960995328056598638,162185369996797057495121964240382140528,15543189159936048989874729290566856589967154693177799284832928095921627697168112623729,11240925972041542411127310253633458757111685238,152214456206952561939174475619861995648,2047347418577496177410013833326671870894266,212686864563104973562392894458622157037,46773627934822069263156172106912542331429561606384,1897368297006344505290848785306597867057876306666522388405495634995192656236093843,118124089105204446723271751375715884856736259052681292000151581539434822657369491969317202889806127511,15300355596357522931172183469298501852510865176346818568407165998153376747600278233527,1548274671820104053949803458461376439879178462926954608180789913146376300043783662290594668994,3833342416115316345683268788241017081729533674434009879214834980248312145616213664403928511529271245716673497866441826767,10385831803403870842890248682512851,4697656368269738503006718658914330323869722791773598572435411335101823678557165310244937231035393068999090683,5890277888327548835528086530346906928314774054749723450337992171760800175264236076376881235860029024847995391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13023762199625044538658810113927873175470353320333123000946199036969764389766378260879784955973077038443736395584126719408628532617496272293319861731670963654395093706485907554811836531750638701151021821080166657650254860398951759002249771938776811697579083194447866801267408684344676496070097179357383970625884055151506451601602758221777121987783636091437240638906671015340153236621140582914837368543681163556717538546317390708812803639568928231162607461181984769598152381486365367151727943143277684486534756450072938543974639001894747734735736462733586821029788483298471070957044198221054682734944777934431059009045297206855361579056006722380217741781546932207732091460051169622174596184670418566789021001564006742668283306145814221198091251168488565337796530620554661006295548624342621037204675649913272147871988613257906930600529909060451567521761549742503980968765370726216243342358112351108989106364801720389109220713987314869895941010835491010915489454900440549277198394733848840369685929814864200951881040066452516801995317473681985678147587346072323412977029943688221132705928022145406855982203433302962253374421817181431162196160474051466743020425600421906182182914996683589816731548649975332223137421110295534000108958771368560471339436798862499119056320996841757114864004531341672285698710705585423787406764932352180035086197970801393077534477060222093524551792576134784815601746649177038214270130595887200637828907000682928168959227914646026675517081080163264216076813950595378645865603964016444722893796809017472452675381944862251367754497714685355567304539464956364943784542537103975316188265177501142948829832180975085040818767080904995661391906580438197108833561860957040206681959652559303787535729325393605822773901630280719037775426288661761050937107694673701431700103553865002032484769783732096285658056596946009330700014631019133981420346131963990383482367811508059434828259888300817672090340038894581510051679841605952260629966809728554555551183628731417586660753702758544961470681083074510603276020054499018149664486863382441432688770939446745070859153297197030634102085262578167134342624853030185070840257899142365703437728424465022335618807384413155311712623133134185789809101221925137399381122075933558268307893837816960760381718364740537752542622568473265965363622183280830058241689558874916626756458307559377700221376601794578846394317983965108353484786065545816506230794298911951060184881672467947763925557807469462296928860963549822505964834640700120799533382476801137446755087353799634607257122171988437269017999456861515293920131002323357313335902141190317826689864869103565636837957897253677252735672640508992057821476842351147001989248129514150176791858363413033866050125189694771616942471619520105377760686659777599430091350936493540177012141509788948951421762902439192052851435820436865166539656556659377441204)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [308310325320554328553398888,231612340943157288243511814612621809943588416259859839244799156886063136350971,37783526051396674102013,102316087614380915584058037888102841990663971316483,15543241089072882258905746830993520209026875426523333277143425830317871057667420562358,6179764406611244221413765055219356489269991388065125344194,37189807122657830151107,1393966071924523962875417783028799439250372,127330231038770185122991288383800786572572922583830969913095847786120377068801308895454164,11062476451646845516746770091006193700804273115,1125541151764393994075834690549720661539552528582910941,1043089252669605360146047423106227150589110663328240425943433956450477856122454386162092975087,168167626293144642125332160143993218032,173312929583763744167497049056825117342246680109373061803791993917852304121643916180459766258613561827356218943442001609400034303]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1931060109181913898908030450053229697347370482203944019835942935953157188296456357143700051203568222556562919624445324044148894310874784119037339650309695186071598965835844183690413184853246044666249736003157068331783879885318580665959593081153083980443662215448513864786822903981130714073573291155159698842160219764723644504972930958877244280118255618589164012988327831209759038737186672156215530982751381926218637043228491507938385405037001428034322838510401455495283477366142618533628734332622221792647780966674805380008842036931074359844406629472277117620059351493220678041528182413199197535483409946226952098860632030988081036073762899010937561924534486664987082117698180109494138659984863364920667870951947713750025851715803820936283749803679113780099425432580949074176879836912459129941739257161211746958961581549102558309944043450782590195121863107404962651423645387875150819300620502027958474233865527068943189799496676541447479995609088285710312301013533456022460317549604043029780049026603222920850232792936667373389739976427130563097738779579208846748305933688722020529709751763017833795658455373807230341630779266469886284868190339306319578669787005600953517014883323253562091384943558932632367786625505245429573730696112545791620889754432616164373637623025594533912517128970728463114707207316615312643350305806241880545883041233682309254146421469434393366160804226143385475628706080599866478213573775775097832693593675982412403227512692501711733489597918035099625159364405050580869410090347211392004482831929911584681075437641755822140563116071788440756081653646570795540508018290821806135552651491114824724515453876007983482666900193951226070059710094887244581901943139987538485636485551507887416552456959988823889668166543241643392108346222339712496962965055658663022334765933115508830159681298113500528805640943238685119370663864086329662336363280962805608181007798792881441475310423263738974200017095292622266485609540212280159176194784903543548235195279718254391235219195323549763157423887167533558770688230402143507697584679150566140343016252645213858261369711895400874817597868902516788864130934685266925959206323113496593567820668297339343835563122327328124729478582033506100965384073775975664438379598112999865588776108520781700017600523562293222156132334040978725978701854215349855277409838241329285953301550351872501336087960315086493305583539653976597980619410447880058708972762620507280189093255085109582025234274608934230754416309518601857984778977377517994039441494429051360334930907083699802570372480811303460005657353852893116056527709886076014579894450952623501294469418871671142152032523172707192003659215482946018347890680218759362567470768494205613592222421537610321210605373588250284957300385527896112681211590579992161920790161645307006431507852231870268073773413090691019085449201365683497)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [231612340943076657716685004549556292012400292554521391342921680359216859030869,90623806569189325686895396437102025797204108649901,83086567541981794012677911806477346222,80936821775590413044672193149604528948513219730631982091791804714075287954360650714629190283646543288,754365772827021596664043802085128278825759882001294780,231612340943076657716685004549556292012401622918520280949259505709107878274535,231612340943076657716685004549556292012400292553937076390381269242134416598517,126832239913568869924540511714010520246911249730644357781524373719806836358418693228897791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1176771960008136988880461123659908307217347974516591390134631972002281932696211756021760635381484558389270511708689232762993072140925682785305407983786975213267847863580450058560722771661637364142492153814568277809713988291525156670122989122612386707566204017307698839741665404810924819431701836478234129839314740836587436136912263649536783814497351770428700700656014763420742007656473729615176651751400025582857863442459396368970151306480413440588942186967388576278205364679093101478186298102992434928341187882503060525573049781110094748526320289188637144552052284764640829701396709987768583638756186798608314649042353518646055793904369316556822111369254373945368719945085172548978000042487032071482447107899642518672344060831937946496226753382129714911755323522382048914564873460322450762108107264750372548605980475754026141450602555557687163948282377264966230780328274059870126730228858292216206084455247213012123666472685392416361485712703706165462931042569432433643943364432724451180132561711791624683884342556911635940289527601370234000099218151660695802494834617591221173452286988072181113366164909053379438908178026886103362521941268089134904705142830193642863028849941528254788896673890939480341378291747431140798174529706441735274205838593922250557223512455667650215349848048792213850522200283239314556837903189155268849138756634908804103484452528389233266593112201970505476743263805176768083914356553303516624567935722126993966082804973984869963549914693929926473475857409504683323538703790911160963692404177018214122663023763941448366981281551288845569467778513261972700207646197005479155994202340410180584878968645162058367716839561704304744511085267896088930913983585108165286805019311515660672631225049068695160729183048420306855013389515460374029549135997492515104121573698541160172564146635280994463184460495091712031179493941275625583613484196526852896956948593251961534108264933622916268777236739529575382256527028837620379575704040123961425836721157727051792171035893570504311559577242186885028522093662734830347870981062720579591426639650001995775439051441434091430402744552914163275750076589422629054136987051068276092523884502765378864495513135340295023891080440820825258379914326993184304752062204541459342048482281141909487517350833925740935191383182969591257988191969704858038458316320904809261463710978121588029295063548761387735283508991043611117267329754880150083987224503373630240559965888134521490380456787325907655395648618509284929645144361131175173202571117428047044753634328574169887923673654933748581553556070562786244445837776196635636353600217215884580193743114659232429157124380632345311131345080729266760087492121863986202935689061050056122556966709334755701667265511688321171180917810593482179388684940582643811358375402448101969602131307482660478263039547477210043341994771925180485288391763724)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28272990837777912318931274969428258302294957587150522020310213530533996183,20284846164661863190820631143327386,270824769051853881242330780,12683466111547864036780800220966724672272453465507063518162693100142149649062867213855694714283682,15543189159936048989874729290664978217527776015279058048311473007518406824698707945125,2436557382529864254574740088486,696982703249649497591336151901919766652585,279289906697023172663289515,3723878399419406447471489754796,297422908529501675373438658,3109856503562993133414639052484,75531998053513619597497299393686521876617159397679269974255316,37635411631660360902403,309518217960358054099691279,2535607091896960308352077571864,30992789678531565876365894257452878,10304662507381364878620179015968598,46408252830416905764208795625849718115499338049384,84415795537810231953065727845861959529,127329805598196113325053782349730495691339089216864679772384067258653945635657046099699578,25962752096817538851017276697520019,231611567637446430501308454216036657224356319721860655984486447093676652865516,1897365583128592480416753317325004003221208746182334140856638668106550219706968052,967672539885605701275686087121176542832096507857010430077408046994151622553891611166459542617454106847231]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 18532883285315720418658433480274219902000639815030285392008699950088169895108686934479941012533836445688846703216879786628228022756539695558345171954229804338939868136014670612930437907792378496434980205004287035679467751315682997582027958458577647793308277680451570387483566251788301507177110144716860939071653780071629601173198128716948338693617442610046515983487840301991763190275672290497112722664057524170596764525073404545481001608150897397572392023454592841389493798018491190439321594506365003440387361144957873685074895301942895375965653054561575451761811871438677956871254746938280081681570146750498060740316320985109189726111563163178305685978732254342572702563381207051707807106764168774449848530563637780179791078719506180673263891995151796984294309580577413827869803297737644041293701819383888045789252637736105791116364501371836301752415866326880335875722934831386113125523946745287194716134981398448494525838536561160297060899627243734695671729868252558210296276684959587865576910255639143294161884498070897953180542974350404139914053372872375808310864498044448619641756022655222153672906786741213650448335515767711058934631849887250236870134435245693101553413461823815559789075622878462604164806575078204076728681133946172304232712616890656591585373386775318758915660432876321843735058483922897850229502133974088207305985824597518548307101676190997389657872557090157291065555618676184033505649597892565894556876525267053069681507366314387871158158889096685213013556603738437013096321842281137485149329805567837434902892801540100107478430785869554410041376258007648635903376707143111292895703349129562132329463825438836264742085441872097533950194648919259970057014371944866421208331332713740188159470998214854882172577208880106798808406618400443224664607885328523441248600322842617780086150963886108832635331161003924777803524726572394333123561279438853320385047493119162949054959024791901506948125124638547483826549845305437735044673716733333556633560116631173813200187382383535148786631611822768674846007573015170682564936795375030598757445936612307779566452937782469263527320302411191425644578509423386724720583655521366640435213185953756255214168531026069460426321638004395311416855934410331400057278740198786160418712891247933418391895056423410038505333121994079284111490584226196342626262199535867610775240792339589265628649269492580689208086524431672187263384944716541358082199597389239676350783009552189052855627581439245939363866304887523581048312205859731933399461667302432367974529016271742439793748738526876410609806221604522111734688140403361617988295359182717000525701947950179820556004028071570345171252580978743063377810739626079730293820909835225228764033276255221011139574194800152844764986689132786993848890298641094579457032857803179777743416711089576687580140431777220480772537517389518784724542295185243419539582765528284992528163617259903301680856809146391376063090395744)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [127329805598196113325053782349127746721345983124665728723190325467616308234501450891470854,383170293290765978880277637291796323153243277646571543,26043881735236867899202532417644593,10304702164988673973479291074095155,2060145019929785963570591344692,28272896385815518563633486081886477800016879355126574266923413642557761589,304684728399063645894780983,379621450331966111025309755,10714353062808275054572889585591668817023740715494673944532024465587317843927431868301177690204235,307104351286267039396440142,231612120087254444890782762227928089801521930265125893945218257322086711142480,8544958633397191798143072298041000347652407955217416543798491769424396278097220159259507531163812,3109858921119466405711731140817,25962682755250377431154673724074259,25962752094404409668349484321450260,15543226267683140787810550284069473348952252382501361621193252450007616478349926312213,25962722369331634563323470496049430,307100071028972076531165463,3451281297096620918412290781458497551198868669813137119343420821973272,305894244748919932557601054,231612120087265963422684010670223174585799831718660773096277692381130151405855,1897366487754289646949530063955362893178942887566634577428952869945412981001005345,1897361962527672924861314939351556699413450298808319021870682934125298991464688056,1897361958441785164376355110443763891662331622550930799781687841164577015518439865,15543189203359076480629621420271891081719218361152362613522343245823616216285322389946,1897361963301248161137621859661495885270739307730099477397253023470005520249629115,15543189163555104066571100060419042126036043460250129393306226388846776962806264605116,15543189203359076480629621420271891080988289098404392974930850980890965750418290747837,275659882268902548737272254,1897361958441785164376355110443763891662364298963562476752737502270497777280592319,1897361962527672924861314939333595209532214798029768400346713196155233747113847232,1897361963853414889712006252251663773223368626478760597630127616804119587335416257,231611567192600728073285523970220858873116141384309740829516738443106644371906,231611567853126003838513572574103662543650007753798502995478804342502537013699,1897361963411096457250507104125243959903674055944159385891839528669603159801309636,1897361963853414850219896876542718761504108245102348478044466841598202866968799685,1897361963853414899585033596178900026153183721822863627526542810605598767427070406,231612120087214952781407053282916370541140553853006308284443051405366344526279,231611567367846963829802056269366327888299423404189138663456920146757324614088,231611567192600728073285517982448650761081968096197783178626592068562446166473,231611567772246163837061653189371688057964076028800095025752764202471692151242,231612120087274190945470616700433949431712618471185686775605860280446894451147,231611567192600728073285517981352033818678796802375857050511804558518147590604,231612120087264317918126689464181019616617274368155790360412058801266802797005,1897361962527672924861314939333595209532247474442400077317762857261154508875999694,1043085767703293235309366886793558803682349621261414454162841581289352682241624261611973913039,24770925737836487439387515666963169295551640388375604421283338690860437244798640826832,23799591291723622903927784713551409842230436968849534660657432485990985102196036577745,2912634240064169548021730700456499610359254392224707817444792522418362880159263186,15543189204267788416042528249965725829305384229833441161184435912941725441346314938835,127329805872425253667506651093605240230271655040450459593024067076589852121778110019381716,35421856179289668889045,1043085767703293235309366886793558803682361595344329128028521907019248788404379178300464048598,8544958609025378183654333536612833719765906189060743726160587993236985312655952204295050740804055,1043085767703293235309366886793558803682361599729369312359815465270781343140083736265635113432,15543189203359076480629621420271891080988289098405722446315551140583914644845586524633,15543189197028132217627209366502467367392625014497065701047401231523086968056917764570,231611567691366323835609733805370508965211403470474735466751442274450368604635,15543189203359076480629621420271891081719218361152362613522343245823616216285322389980,127329805627843412513350450048041846152638974197142438813377450988117660026113559387679197,15543189188885065325965096992300977071237658117760866565313916456350082757354748619230,8544958609025378183654333536612833719766372124583888793201885233555992313839099317781660747934175,307085753671212168977492448,15543226267683140787810550484985786700123983327027082754491613737957425841523043314145,15543189207887063849813610807100814850864805742245942050381583218818217206094056368610,1897368297006263686335319472342804425403269183224897567587134278246466629539965411,127330170293263171387777494160281713909585607274361852335851662772033910449266230591203812,8544958609025378183654333536612833719765906189063301933937855021036536156150267721601419336919525,127329805953951029214171124036333843248492551455479694245846031403018172558506132870506982,15543189203363162368390106380223383551288589615228383839784089984635984393041316129255,8544958609025378183654333536612833719766053371499161431681940717989797206024756695137477354039784,1043085767703293235309366886793558803682361590959244304097865459713799253193508097367321520617,1897361963853306989040865510736892353207672960116759668539604047550719958753192426,217616240936559645824559595,15543189205168327901925925252803879021911855122024658251713025556032386368482621499884,1897361962527672924861314939351556699413406740006897150177527876367933604572932589,3451281297096620918412290781458497551199007326351534793561539580242414,15543189197026696600463892184084265832766358925992460720303437562693788255576644364783,3169277630613869799247730158065,25962128096456822802554303413791218,696969406425897053925368457537443566365172,760352081214028228532546359205434178053453089508469246,20608790240389321066156776365107711]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 247717836991144847740359583260966590871538824514621363457842643046046956868293662243173314240379993939715226032870615455927702549177998233189386026017699453239728794811820377623639966620382321160149281214869101335050217770339620088097856927067706558356149792501301782371729859151016021254201212192773788619036866755740069664029167501744610448127363207985851391487445197103668965478429051364472289029341304648643430614550430997068425746023620522509349168321637468111667560266537827800852615707379751425619121867110004485606382454698456368134128667115592493348991265490473088555365276163571930499374141204990521763237543221878876836037659119413387198147785705138445894270792509076592648364366524287672286270883315238346400058304115127635944260051804901419249417636677729729276071896874227620279920907261854850939451901239193049620567633232816468514621723596084727653682090546777540923347500227289745435042513946451794451720234768449959117447099394556319747080809805643649833941018685485522506480434079269511269891967589391590567573675703747694959584441793974563605112704651631456154674376706346415386218774271376322220383656689752422930199239957512220758852418976386525799712285313720479194419184106060450279322250622120946510830459808385387886066395651085262976999205880505735350221379183591650462765502409421900780755296154185811487718694152725408508191590425908453685972980500057693931138749465913335375042861919734259788930138189656192948217258490008912772406702867329063480592915973562077258408570119214887243284201549758213292539747599626248245657498005956067318469057445553561629690089255268206460010654605237505429253682802817704803572733337915722143864128172829706325520538275186905616523541169080703841988909331885541906438470197879238065843604798707904697520786483374239583534536276134474567652600385532275892545902084188112788414691186523951850871051659245944878676858284991525048628730031776911762438612082578688587047624354382928671459377545816339900153483590223629608817453656057873994437307641607727113603172993611577486195609674450974915646130062188245045903274671655408193164720766601644821823236422996627886767647274476921230924510312947744688432980485730512600001120035904787394880398211024632533712465642028953531964488273119591717540655470885878137700270076471149031631592444958990477550305734655285192360757591521730785212699940338026010454475099856916636235855558919315706770369191789742555592968654453676372008330106285049571257637074897154029477921477603152059362117461708902023889737393044930183477314135000257635877203254493695882917267565611606128843894033052548127414548630701457794889117041635571927628845211694343987763040392473966823765721821870888708079086367577126056833462886949998156223086453126934203126380031639787851770443443637883397609979377877824969066292777169303774738110252661984685414147142693625125253731889080050096383999316937703295916606441442722170236743236348686704489579284657804107781260304724325515690708706734296420752733913429391626188428034477544091939135987870581608938070246772819561679523003258955639728746557540587852311539906860717856220911510351778298383938775439037151325747246435573337315050527291674197838971028636)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [127329805627843412513350450048041846152630569001604834851665794830401486060964388517587491,2905223546352981311514622157415943584256645137799015402076448987079248291593955877,2971919789753675440078599044780947819180128651625204916700747985134372327619799590,2882991465219416601993296528294275505948817303401992963518444560616295044056328743,2912634240064169548021730700456499610359254419476396947912545702122320805244152360,7193253898921874601464748014352339594539743771321326521841234811215474903861853417004385517952343196446894634,127329805627843412513350450048041846152632030681669905414311923709181604500046569663506987,1043085767703293235309366886793558803682361595343749216090574214324853751342357156332703230508,127329805627843412513350450048041846152632031216964027387510487388563338945649441323854381,15543189163555104066571099859380108172929562279924613058246101044522992599656966367790,1897361958441785164376354963303235860953326597032728810295844476933228481995418161,127329805627843412513350450048041846152630569001566719238643233825121675128769247524989491,3853565496998197967562910476843231137608399592059704761688518193053212344166316406995244893946361757832398146371786156598,1043085767703293235309366886793558803682424459280166323825723582722687208154506393094408088120,1043085767703293235309366886793558803682379561950581229453361417204326532913285846049919838777,127329805627843412513350450048041846152632029566540082701884273917287303934463928175077946,842214023359779519067678793794066980907571033683666958671867390985133459313818910051929786078447524620862,703349849344755658013117372398823435664029012252124509252610056053117060179419714474127865553275212081727,1043085767703293235309366886793558803682424464396804842236345606588857376123525556590246144577,1043085767703293235309366886793558803682427458283087369553222628437508219901452020828574034499,87771980290527378843630306196631170118515689860328382138159350461746926472731362516257329674004867657,2505880816689469727835197811275,249913362270612562563849539568848874060,252573928623278292400632431446867749454,1897367392379986813482306810621644763791303092935046296841137060603721025292347983,1043085767703293235309366886793558803682361597537250682616711438562187821452288471040372124243,127329805776060905460800182504061259834146103870757151184034285514941336402150481711835733,84415795537810231953065727845861861974,2186386256367722370325093482482009052303545072994718780519496305558123582789233243,696970071039894946382862043457019874257541,3109834742898240070094595467911,231611567462206777164829295550700880692868129382903465234004424424721841367737,231611567462206777164829295552893445419196265904451767841325875808671089273645,1043088755042738010340244968838731162934615880514388890281051858921222387883779051679063714612,1043088755346368916885493625729031216567140608851232357127117030008851349269395945336706214742,309522350427393520863947607,170161792894508560212138874424545717083,1043085767703293235309366886793558803682415477987497163157878523786376658778839742385438567261,20771703155600364181283541454302047,127329805865014559956318414586496697189715628937862960639748004717100032075857893308476259,2535592586705766480248910162788,4576211408288328550,2139382857244862179753859853159,1206052627795613959184244901320700998868553192651369225057500002499394332321774303860111682411,85080734083975371739830841334800853868,299847549129044784972573556,278084522940432892753095541,291385216235873573263616892,302267762221753456221334397,276876482852898336198142846,4090307440055771812398194142079,85079273245348761317871070309357366144,2918653654321998732,30505942512520507894598563736071053,83085918386032233683047832667863657358,168166490329629852186982615378999815057,1257864355311818869322107759509,163512407205091910413708970583139003287,15254214270175963456093280316828570,12549966921803050027306061890632912232094571496302887181518482684756341288579332917916750358490012,10304662544862787635142154567592862,231611567138672605006020207564742266884374653004538542296725425009390900784033,1897361958000005980209317540370368650316541263079494358446688552959521405017238434,1897368297006209705557914815667526784070349898818821609321928556426299203587648422,127330231001695909071695411959977445392076146364009123902667657168917686534862721640278957,2337507671391592660293560708015,3783299521305122719464814521270,20771693301656044341983921701530556,5431578165129668052771499305767661065485020290181710641223328147141913528941641286908854735284417752509590463,15543226267683140787810550284044953420298398106307827285547590372081065715125955046339,257525109386823801441332164,26713804096576619523014,307104351286267039396539335,4143782301849332682,37192960009647294950348,33797696112044148239310,4449996285621545936,20771703234185117501003680843967441,1383075036498696192120582242005518296689619,231612230515135109067664405591269930853664916976904495886088298649375598193620,170161792250678183373074771596774353879,24339961197672090489566136931363805,19797493853822893942856396669332447,8544958609025378183654333536612833719766372160504311329220960649790851351149627349667042401692640,298638475933664552598547427,4215848693054024676,1393966072005653598868483332525820375182319,15543189207886953421872062158080215894771009309838702832638028492633334605706475580400,168166327971279129481636202253006547953,15543226267687116247629486594877782185666563858906178417879450096294758141309146344437,1897361958441785164376355110443763891662331624545584089843207717337245495990397943,20771713137713697438699341081979897,1043085767703293235309366886793558803682361596440990622912124667242548008906078473896132783098,170161711646012185798405682065952615419,2535607095586146931941193985020,2080055731869835063316160683557780145875967]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 68149835167512624991969671471911770287231459715676985122952238987723782681489343545160603641730103255562309768488556173365822549436140459524882754280327561446328316753003417525884743092298485574081832979523064918427489971442561397058620407594338105684777249647457680421998544893734937412524876906334242149173094496225259824100014439136084874395911906657324341771613904982581360590935195759801932968537631260587290482366124629155950773765201641432710188097449132943931990192118458583620153342769264272532337508385662714335502365648365317416863453118489432244279211363293158533709567594106103018993668030952459821853017630978109265899434870002890831670624935821938675278623199023970830264369056583294401180950030288423238176017398314456430477349168929866861689062551964883016136442427275556520912874071611870318273538925243024335327397340763012436992610737648238119384049826392396170579286598529669488149959200773233995529225804469624591856903779701468668705145723978709877037395532590518486945292136732428901280470836325431400493039603474722752488620190452317833674224721685137732169132878909010291558368419701546818452214056488242624415568417499145809695584475601585575810351240727767276485510007596969203618602173312353624661367876839752198458408205241687879763059790822527731966618204333438793819859668031120616234796995968089672567689252154062552293649053999662226444735712784555960446579338214370739215054911552061941235751079533159664331267938487871402787593893378717513083641533000004676007173294779188985009025341477849682878369223362785814307780093483916991558503909248522408996908944673631389918105291388832457843459442804866266157689056059797990113980060391512020308168982932285106256066438282746881213769266192133715151145709270053772900800213791847495558632875037870474345848463294950531914137785048925549261399778152202898674559991634314316020034180345297264257429704333083217420235380861486069281069596027947681869059102668361063050720061798601111944905873388991321664090905110945791364146315773045879163089476806915789288017264489578385132632327007115304360713189981082511052581307551045815312301081548113515206811734525891910210500420582394073427833845123634241229687516626276649372871017773557810739141257452233621370762004566572733058812555828332354950151210543438453461406397608212077352999090463267212569544261606857217660527687960911800797780760696830455846671478286887516393971812170916249867040931964222060263158070469891640770802608033852995072299834585858492668079207863114319761169009859708267382327236252614173441753877414204306866658220847884633199130703863495644252680981630463582213823328224482312160829514554733279403232794273506538802576990601397028313862953743848026944965250158876651853652298394641747846804886024451566708750613564198209879851012167355196717732002646159525234336032141792141262906121838745116347221966634833126090100666045946759148117348396995510074695775086881798064496987941636401487414915014789830982494771423484155318808126209643033957199391442205626985423225050393148651670446143713671989040138980765379167858264694908155788592648934293665023719967756908651378169937658872645141792074631749438893397681216414781732823093282826318178215839733767427002003386114433527672195905716505106105170537939921893775363581944)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3169280050826692269940902636553,1897366487754774932571958812851291770711250471057883107651300060582856217615903767,1897366487754289646949530063973324383417066554712232150995013238206581664606301221,1897361963853414871611456121718397309518707618347905042820033094834741090500717607,231611567192600728073285517981352033856790415731628831367044819535515269999657,8544958609025378183654333536612833719766445738255051731380001101469222476160410981540399449877546,37340732098655847689263,168166490329621386016770417237462330419,2535607094701207619554958093366,37340425860465639795768,37340479921269728848953,2535592584787124941598073859137,231612120087193560418643806635176134421263660664345826329645072009172366404795,85858135906342243409804366747903251423831666436633388955817406970997627488859524741738589482060491966,231612120087236344340652228961464385140513799409571083850696287943589876444354,3109815400085126236027799710915,1897366487754990666447749927640415497602723833990016514172279131763562018749000900,3644650234838872595242509937864,15543189197029015641159598558667276977998431502762695077946476285832251295262766509257,851205811356589010597651757875016890503230607678864536513787169986808604989691278574012140152997775649995,127329805835368168927817498133531184899233340256758090561081334937968145796877845701569740,127330231001700433304325860377015631424265651124298616500252908578599623810336388503547086,1225138824739477548802020818636352503917782,2268133457181772457212679531739,18580866228942576397764403560688860,2505878397657040688696755989725,299849024255924980822977759,299840168900026480161598688,37193104151229019237602,37488324131624394468579,35569592490193611893989,34536358631675202612455,2337511298759311303325025545450,2446446394848579975304794582251,33946062812535436324076,10036337252264988634854039911206729518101441776,3297028590788553970,3723878398533314187198811385075,2505894113692731734072867925240,56521090553835355034282904538653297388353384582603117898386570390077930160216681642232749454180038671776564948418,28272896464800540833122345297368053211809443095712848148721090012401085898,24015403015424706445376279420251596,696981374102783336584288458179772557340111,20771703155600364181283540649553361,19797909859713536228197193616960979,2278086549505768253520467176918,290413121767783565546040970512429999264796052520669150670899590665623925927398,25962752021863400147132921242693095,467955343608550438691970347097902056972453990315338463337998484888273038140268663381576614890128949356746991119347184,463021825964109764897473296113683406780482660503958125218560058548522529542894315951364435853994678534061082234629631]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8270506226373014478205871640936852041094050634664423593815711182032851638397400711641003921478572612399274835573822413547740291134074401061923369812720450457929184074290547928055747002363271955502782497599561547393086857265699636728694036196598809786639218790674780321979391505053072403944274284424960037255624907739031622440294494594984285548219186874450521552128559620588890959971897158679462696457034244650790072528138801888663796532265556382467528278675870339961102322178782659175270141534642773037511968871031362076596335730587591068277606743131300027350476322912052437640147497905682844304792436739332320116106521632887939662952586595106611186373741967122621689975089698470724709464402000011740122545428741293361741976391872829583328660697816190775825416357717111111885320136916851061747529666934595654111588260392037195007475267155721257526048434543479597270636482396717449781884299708474112598753101980994355869242967651534794179296018197374438370904145087125903521813351047016061114101490201987033097097762396597224959234706421348349823669704720798176117571457567017533879586443132763527290282889305250043355813305975032326117891288937574873235308019193555877512895136644469234018171735195209859378564788799848125741277963467311844686205594624518826402217039811186714204463785379909721623289877668308656958120995993121489133322046660144458149003401979670947558557513286149281310996860718292486558593485489511287853082461518538769522100077167337157304787162998265336347673400276037942746553073573342305810009897105386727193411283562789487698841655318172435076310238791126677497979111304799088224308501768306526767850279474671969989140123594301647131300137627312025503824932054960876526868846913217641416242629925626595909210923533587436477466241048911245015791934153966324650158833845391743359199012054883107031194053705623490889820568920324436795558908598890583866208566681671185921457214865383362625249965164882127957918150610458977815794928502871804683456408690667891405299995387527454006752219026505267201772866659141344076166188869592306629485288442956710203806955287889306765924495777468330267442163515175575450089853551598340928769230201167192261397176983138343756958139946268232684517355390577758772113116564480958084516994923480588901117285348034148837394726016259566237010307322278607525553926537098041852466919502238752097971682124280134996209249830992103067980944979816487051401634195795274964740721894583425962056998815949291330960486509380905699692400008746706642757878815955649061239882994184070213531054328243026180023584839046922169486430094374875881395604859070278387640751189517448879984127920262030513272521770945947579868658629650053496195645013708092004074159527211565702459461046083432417946255786956961451420968747885401572651691827549214681287867923045606641674209483824073349796283107598267887541963547394260884149876848037287628749706594908698744854654616567816699054863644180352409235374355214959962721989367858224241709333332686674415649416559933057578538116143497392090926863636498425964463017936165406462)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1897367392379986813482306810621644763791303092935046891059609915297880306927775308,231612230515135109067664405591269930853664916976904498304382731818188955168333,1897367392822453464766003148293383196422130399993245911122864935459541044880715342,217629079942477143446892111,3763492480381408793662777601623,231611567192600728073285517981352033856790420518317111910096171755863345475160,4558194832501616217,2268172147087716845430224957022,1897361958441785164376355110443763891305497921302957889455454692827327598257221215,127329805627843412513350450048041919757333959276284025730832067627515464992376306826980968,31436170579446264737385,218839483087098073812807275,127329805968778750341495661497108526455834089987809980286407348037616253285097708815625836,15543189205173187297519528239911045405377126825589711003864477111053465949786239643245,15543189205173186974000168234103367869372945781354142920218744040566596176542916652654,231611567192600728073285523970220858873114809641295165060836702066587204562543,231612340943153997234397172200537232358161982206128303465013372925587730968176,231612120087193560418643806635176134421257676623346003355409872314541699739249,1897361962086190324795809674755648182313851572899947480890480731333751002299870835,127330231001705862163138754366437492061175097967062426810617765484249795438367066616213108,37486108081297681329781,36602447773617727254134,15543189203359076480629621420247350198785415862025121803390840700179780338543328472697,231612341010568673443289662541584164798354075044766009144155506347116894072442,6991157224004385253238476436676174545817693649579512197331118632324349153114507543185173692369783698127564411,231611567718387154974899329192789479399818873450957865431467992834860492238460,231612340970128753442563702849583642167824629034310292510344647625461478698621,8544958631407412911081583259501988412723773344130454091936059116915526939133455398542910652657278,1897361963411446943139600099822197309438932046776848290648618933450140007703490176,299840168900000091882532483,1897367392932881406314652168892337097653836479096104227002528612291558272521973380,37193103907133142904453,127330170293301169752973213905447606283875548637218220149082854392302291124889916695096967,1897361962527672924861314939351556699413406733358242152462095704716328844011744905,127330231001705861058576259439942204353770156255061768498555107426866157105987192177536651,2535607095586435232696021528205,1361292981876127957943324494578597765820049,1043085770860434054379253682760991037312386866719251333994206041866233793995864205486835347094,15543226267688110099103424436063172790510731750571332351473734072236499991967491403416,249915310332672464180934190516688694937,231612120087193560418643806637368699147585814118915439646780518652051381530266,156867727846904409283745762511472275100,1897361962527672924861314939351556699413406740006897150177527876367933604572933789,8544958609025378183654333536612833719766421212338991044526338671314070387026611330463266803527338,7009782976277015128493266307801052707964805837505945954158656626482283056618449259444682037002502660605062838,2228553230127360261308256530106,1897361963190240574153209062927331771953931984072432348818807104848223819898269371,26043812393671330495384355800755907,170161711675723960390071533256829284037,20528066691042578149846847555350217,127329805627843412513350450048041846152640070323522900773831326080766920202174518904467186,379620269830417386161745652,30412165820841479321310211443298338365496347287760802408436351828420784382415024719968246609983320900281150411633356532854520,127329805657489806081788398391529946390874330859581699710079855006672543599739986701496133,127330048876457407279710561692707162234026373999366887435171374332096719071135299038850979,231611567192600728073285517981352033807777796386826369913777346587670503993342,299847548876717855339163647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 87107716280444233544380305204025869493912021117293434988974234884092252041267567875140928782541909406079719713426109474231385205015030612752797458963709069388807589734470424252976041894627944054836228438131482610257602298026289454158309690846514722108245518983286921375948795704836884094603633892144981791374989266402690092789701629924634967132069054939634852988760834651355116698909815292828204684523493553374608452501857984887793672407374890203549441999405353413907254989051116309616779777403906554637926672553078311665088113427458741917882139858358677513988220330436844783545576861128901167693518258369891298369920425836415418950555502387048364461459392656372439545750452234288784749802846591510685817534698040399499927191003533287393965686007934065239980801660900211434989624182625437622954319436735471040370064156971901119074303503649321211734856437662611458451359463550089915574513182183940071128015435464904345445899405634622877374788169061557469438368660422336616519056921638559076018274153555415075266354352729904178601480105717880115765472111827029764722639430655046868607498271411464343553484077414736991098144021940668433856150454324093061331709652855093751273046878592086495571963202788834554467648318739969469051046727615729367241390583205068203787955808551271429419207764077307270314681800669774866017167153560958563484197393561082914636984433207810884013356748251277831671986355313204242109311967463690073508862160449640922054057796808767048724223808106168647617170468306293214636318591736781835318606470087547227488684887626540485899664834927446439356807698815321472645425267981781713524902613233245582712769381543009692670605714043792957583326545306846708452347385509877807591922007406153148035194467730373916040970377082012721910604219271055453797228906302363275295612749094283979205552669829500492802922814656821896200427527382754987451844574567631628264341518897604544638807672279241424823254479708689439759289244693928267188411128275098839365303636839800242125562339039081415168887887280206183875188597123037217986780113707102027829465634802075849172819250470179967984996349525107373820569358073184018690129908269970790264081360134935380277191379774247411184800852410580802284736364160498158495070962938208702406091844544241119084561739412203525608377490647159974636200469482780703663314411874609408679016663575604405359965476069747311735013523678314874480899207882454537357686364097890324800011023537782599604117167039648029576534941740060473495134893800929686320082871049644444196857408050268958464373214919427505580914622943349957729774441979220899379149766400474635952921272030206567648743709623783079868454111072295323786645206969494779415055106085708441576592978296473405667764764805209584226142031620862638652716389194345129390795402351921203805661769702880797530822852782851711060989729465334488752574388882865917743058301527664870615495454409226611979788347223183333931003531904036505086073729153577572535129728437989511500908146283640389724863187504361775243542165945223741244073403886935153658201553855377870363243198273904963110108)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [164844068971183393200086307922794786836,231611567192600728073285517981352033807777795737710034434409628683764918890621,8544958634889100798994882782340681230989030450846974855027075803077945121787336905226560400765056,28272896418726413228128576117028916100203628678897675111055672261236207745,2931567749578026538715784065155,1897361958441785164376354963303235860953288471450739709446319913469207592502571142,10385851542738455350479259406708875,934043557789069491700533927297373196310558497864863353104300552461109981148046168777947791628489211162772,3109858921414632362676747088021,880301714123015026721616968751249048715841144032831039494983274657032083443399583180898866135329390801047,15543189193410844419404135823861560071046566256074331079125524120089303666224192794777,1780227255976117642199084118854865328468173870450243360713374704660925308933654041858126279732132772785673341984821945932869440352424,26713804087780526502057,28272977357804578743611377635653067731160268185657287095469763018722619594,3723869935610359491758892265675,231611567677886350502034413908037001389025174772159076939357532948737811263692,1307904426977070434683766630692430280275971314764884944987977166638533705909240102435444011356,1897361960650397918534281589151341614635975708593991210379926943916391291631415646,2278086549505894424676361810271,2278086549505768200741493125484,696982703330798934585419044165379387535727,696972068289363150149536958678749095801201,1897368297006128825717511580188238338372453820817887601974431766999053566477316468,703349849344755658013117372398823435664029008435327904047397600426877140562427549808033740697660132569461,127329805627843412513350450048041846152640070590870476387122655387299965639716894612795768,5431578165129668052771499305767661065485020290181710641223328147141913528941641286913691471634600788490793343,28272896385815518563633487908897328934836711432896782012324188864197407229,1361292982525214582860863919710736457806335]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 14201229833436241781312394752303132031776827237690391476432868883122712228997801660536990600685947002678851657477451269939144570638620502296219397492031541297195670312088044794781203351488046670260918397772395367488912019335315928619307726318949640569426165018718761914790369081936229125824408335496059841748423646659436319554350632436015987647062600811876652795475289000695123138606250266676941708451979459693888573037349493804553458897793624969778288781488604167753218238266782916421616406711036505633994287473412183056289099980809479481505717449532836315033551395348667044640837055566278140656462990840040550802134715509478649228003513351329812328702600952500171613713072524188776235652330300004179557512737591690723401868123987601267582445079897455913568893081735839975457084809215345844507516075733852396202185057437591878931480557570379685671972254407289350159179472436459593437059978379341320174274939430640438815789856515564337350516234297683178210821244746998505322357656609463114487396125394070589202773785877466364583333844295149816628756875014083961043016538841498549933097837023841758655295896862641325509623951145956985746913683909446123444419035043721223789917547432639922086460357156342055787703550420221153866155235888204832689326386711108949604331297469759386923530713547290306661663709203572125273838749254378891350276773092321590971735548240400784122580641267638483128827081611844219144124974350944231811419560218917906683999737262970345939010736872336553030177922154302331469940844392838567248386344257383509194387239376612549462133418623481055625520376046042854940768259341268192149228903485918070836393125230454908505786381032869707123569117162162989345746157396827481262827818128241510600746814266335508292579313414621292640515898215157057257291443425859168637175488097270234937635480651131333213217214479030321069876781037036175628540134849736201084538276325890805551529305291614975602464216639680472991260241344081865765608812065749809829737301399424096254536732378961071710789102418318489300008478265824459013428967772737027472754965204595367936034079066562794013596034198226543751443381124905099223184675348715948775161118527069916138311574634042503582493034458074569114990566908596492671686211086863715117542918817760530466874202486944570680600274674183071281676789880961660597885286833642026763527816001818804716050735469154868178080495119582368246290445131922689838512410418203284829333483447246160663956792672139247498640776078583515122307998282414514606453393276491935861153200640295474217111818743052661178582331395766822853931012068929833416487786216015502116640221950895447543219438807329993786479556161923763270914027781032194596404997953104924819313306418048090290978109924377100289373513817824575532309157287606357827135940648743413479456117608562654544923615356498490024685955354072815633182092083597171380430229299004286565876803765)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [703349849344755658013117372398823435664029011649522778577007186533321520315228667464121934688199396798990,1897361962085961158666718856955732324227677111050026175958623136837532054249779733,3451281297096620918412290781458497551198868669813137119352219600139132,3451281297096620918412290781458497551199344046042220416996312142033870,15543218856989429599574043175526432792926149718764537377053788801249851877855098549247]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 691188608897636735234200619361097636073400630069604223976682983241654333289095070901581984039004251850115933120408917121203071334667733194354856752187829440861668436490382189643406606628479034541505739550430372835280704294857328787451017877151759990599452072793061126715249331096828509662401931160268754973755204385301016128304523031042759098008820214403435156784456887396962449173832184135009566058502299932800104667833927733511064478947534357327965158390536630297304714550679210081235583639712067845233544154920234854124399174846754022842783329752750659050001197742835374866029593059438101353087825597226001142632966635693538204884229216957396383978053356774610104646134983005351852473789717366581185587580549208974479547739394874042585784250461092166836499484848727257455236069961292442099671069156245543782855500186797587978324670963174403720133282398439198668567805828040200694480526072940252788613264059888292143666766490386538334834521160307159502011823251571141368381121347657773833834370820529725211626804395579539474627567410113786561952503245061692694964523816058962984896578093680072291515920126461367019651627002949561335044000096265843074680845921016210233962872917562750018118899756296813788808351927887425545604172123208088468764436953000056592010128503124200373778503035550319731554512509646287829263456631480392098653783280500797336565217922925880368129639284742127804642095261243798516103386620191444393187482965554754340953271108981452774724320919169521777897534077188127496569619895431773006934210100269405820439507001483682133559697581962939949290465663125430801607502546242319258625980937262613152956780755781801393369254532366556462120955221930336089859252198296729626294900609985966323056454134396080181030034659128434407047879948697836450527368347002939526861489485538448362338462982962277162355888719213364505967532885297162695851778117380003410190489627050997025764732534004781032262278885387785458717295067748533095093471508565904668449921738534858690175185085192886509156644138116990660856028072399797736755436511384189464728215652405741816562319314833414695125731744334827139168826330098809371701711880941380100175222825961619734525346229867869507342902826957053959947331225634415989886204376687554020584418965016564979224546113020371046298850391103274475779573508739494073055215845680168958688154527838548401461642802085995285596878767017939174515665779895831314767310445130512848360738132700516704769609761490449686152870097160158587926338085662443538125985730634230177292295193401434352807184036359865641089457941423656930383846689110696000979776835449740701091032287044860390048722065276466748759671291187894780339674059538764752606195157863079728963274077612359735865997060830600054575196125313053522719008235617178974459605231984697419719935922662020737477514354072253338251182956233392)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421298986461989858204625339533508001855330648170548964763601188105]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 266 s18 13312 (Replay.Compact.unpack 266 13312 4621892327077795420526979713477353242980210525210117918043190988654417142410732617921271384174711283972789158020877973285978720673418213346382253765473752518563890697723269663304719023586333896700238453023952871291360020345120997938142479564566017574856422956522664128089886813781211693434724505312486165679609918124397196968227432417678808169981469176691090437992360952408098120313223265109185446351171669635320069748419575532321405491839487289849489903180292329090404920712523033291970324408409903870043569485020384689348632894706407892407480603193399060693455793908612674828055086012454182859153474059706253689911855093710181696027681496603935458231601963902536997493284792485829985568623513493030277149068322065145637747039127193320892447457610211015179744386506069251003631051633480411393728115166952672203979824082949579763521723266236370178320830230791603919469388754639581275268692658660373440135521016878348370967348001333892316723366276636028104056689853862602902443518677570012446024925310971552591044468160045927402330608310592651614951816523038851150439692644937163683182994485059815936755053733465357987739107884179652762773475780427923641011591984767820103351166738899563538705555394302823939429274656247409719142692167175143728738159653803639281140763397906163289211661047661295767957835612399526896698703250778342712967673660376546027859255587852715832759751663358735230886347222704138045651572206043859350144742871506072585767933)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724117706481557373476080679928637315582676403432898691072 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13577
  rw [show get s19 13577 = 116244402085899461818724117706481557373476080679928637315582676403432898691072 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have bit14 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h14.mpr trivial)
  have bit15 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h15.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461818724117706481557373476080679928637315582676403432898691072 : Nat).testBit i → i=31 ∨ i=41 ∨ i=52 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=143 ∨ i=157 ∨ i=168 ∨ i=175 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724117706481557373476080679928637315582676403432898691072 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724117706481557373476080679928637315582676403432898691072 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724117706481557373476080679928637315582676403432898691072 : Nat).testBit i.val → i.val=31 ∨ i.val=41 ∨ i.val=52 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=143 ∨ i.val=157 ∨ i.val=168 ∨ i.val=175 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13,bit14,bit15] at ok
