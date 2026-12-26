import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 24740957921293) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 112711552868493))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552835717) (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857))) (.fork (.fork (leaf 44533509398541) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849055752) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 114910844559497) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (leaf 1220629) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))))) (.fork (.fork (.fork (leaf 118207768879251) (.fork (leaf 118208171548823) (leaf 1253401))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462601)) (.fork (leaf 119307280507017) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007049) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (leaf 6862900449933387776138) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 122606352326811))) (.fork (leaf 105014166282391) (.fork (leaf 87421577519247) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 53330676293663))) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 88521357598865) (leaf 123705863954585))) (.fork (.fork (leaf 123705863954577) (leaf 123705863905425)) (.fork (leaf 8265006124671624773776) (leaf 1335331))))) (.fork (.fork (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 98417767637123) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528357404677)))) (.fork (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 125905692598437) (leaf 99517145063557))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 8412490009117514285188)))) (.fork (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943))) (.fork (.fork (leaf 127005338427555) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128105521225897) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (leaf 1400875) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (leaf 102816082649251))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)))) (.fork (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 97318390292645) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130303739125901) (leaf 103915728511141)) (.fork (leaf 130304007577765) (leaf 130304812916909)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 97318524510375))) (.fork (leaf 131403519221931) (.fork (leaf 131403519221927) (leaf 96218744414351)))) (.fork (.fork (leaf 131403384971407) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622097))) (.fork (leaf 62126769446959) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (leaf 62125695672337) (.fork (leaf 62126769446929) (leaf 91882494582086001678942224))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 97318390276241))) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 132503030800529)))) (.fork (.fork (leaf 8855301943827497320592) (.fork (leaf 8855301943827497287824) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 103916265447603) (.fork (leaf 101716973740181) (leaf 103915996995749))) (.fork (.fork (leaf 103915996995733) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 103915996881045)))) (.fork (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93696104703966975552176150))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716973658265) (.fork (leaf 1531963) (leaf 103916399583387))) (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 138001260044443)))) (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 68723570745373) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (leaf 1564735))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207)))) (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 140200551768223) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703)))) (.fork (.fork (leaf 15503843527) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 48933166964805)) (.fork (leaf 57730333745223) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 8560262142083443753096)))) (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (leaf 1679437) (.fork (leaf 114912724082885) (leaf 130306155323595)))) (.fork (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 43435743043599))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553901283135817486237712) (leaf 123709085556937))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)))) (.fork (.fork (leaf 1728595) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))))) (.fork (.fork (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 51133264076869) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530437) (leaf 121510330785989))) (.fork (.fork (leaf 117112149942421) (leaf 121510330671253)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526963769431)) (.fork (leaf 66526963769429) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (leaf 9150593986187843240136)))) (.fork (.fork (leaf 122610379350219) (.fork (leaf 138003542139083) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))) (.fork (.fork (.fork (leaf 9298167940976811278492) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308))) (.fork (leaf 1826911) (.fork (leaf 105785658223678075989245982) (leaf 123710025195679)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 1843297))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416))) (.fork (leaf 123710025179345) (.fork (leaf 141302345490641) (leaf 141302345474257)))) (.fork (.fork (leaf 141302345474209) (.fork (leaf 141302345441489) (leaf 141302345441441))) (.fork (.fork (leaf 8302034753247350751392) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435250403) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 130307497435301)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 57731273252903))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407277777095) (.fork (leaf 128108608413863) (leaf 127008828350631))) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 132506789404901)) (.fork (leaf 128108608659625) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))) (.fork (.fork (leaf 132506789159081) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579047833768) (leaf 131407546245323)))) (.fork (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 68726792478765))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057873125) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 140203773485287) (.fork (leaf 131407411994799) (leaf 140203773485231)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))) (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (leaf 141303419314353) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679251) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))) (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (leaf 2023543) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 9372063017957162926262))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 2056315) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768189) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 141304358985951)) (.fork (leaf 141304358953183) (leaf 141304358953151))))) (.fork (.fork (.fork (leaf 141304358756543) (.fork (leaf 9408965512754617893054) (leaf 2105473))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 141304359002353) (leaf 141304359002337))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358904033) (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856))) (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3187075)))) (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3227913) (.fork (leaf 3244303) (leaf 3326223))) (.fork (leaf 3457297) (.fork (leaf 3277079) (leaf 3277083)))) (.fork (.fork (leaf 3326235) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3490077) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211569) (.fork (leaf 3359031) (leaf 3350935))) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3227973) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3211615) (.fork (leaf 3277151) (leaf 3408225))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457381) (.fork (leaf 3285391) (leaf 3408241))) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))))) (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3383707) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9664782352) (leaf 10603446279))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (leaf 11543830572) (.fork (leaf 11678048302) (leaf 12214255623)))) (.fork (.fork (leaf 12214919222) (.fork (leaf 12483354682) (leaf 1695879))) (.fork (.fork (leaf 14228185172) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107233392))))) (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (leaf 12214951990))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 1695883))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (leaf 94567664025616) (.fork (leaf 100065222246416) (leaf 102264245534736)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 92369580261406))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (leaf 102265185058846) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 102265856147496))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536)))) (.fork (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 138549740404776))) (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 138550008840236)))) (.fork (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 102266258800686))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))) (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 12482895930) (leaf 13893058618))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (leaf 131953878499386) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 14228774996) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107823216)) (.fork (leaf 17047347326) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 138553498501216)))) (.fork (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [24, 27, 29] (by decide)),⟨(m.upC 25 1 [24, 27, 9] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 26] (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 46] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 2 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 23 1 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 49 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 41 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,151736094461962,327691245096971,362875617185804,433244361363469,327692318838798,362876690927631,433245435105296,362878838411281,433247582588946,433251877556243,59379265671189,332092513292310,340888606314519,464033908625433,340889143185434,464034445496347,393666775060508,464035519238173,367281180872734,376077273894943,376077810765856,393671070552097,55572729891,57720213540,62015180837,53959954470,57720410151,62015377448,57718050857,62013018154,195732667797548,230921334984749,459649822396462,477242008440879,442056560644145,512428528144434,512430675628083,398961164933269543421546549,58794086454,63089053751,55033827384,63089512505,63086891066,34536232497912903700540,459650896138301,521224621297726,459650894303295,486039175204928,521223547293761,450852653797442,521227842523203,486039173369924,521223545458757,21745864775,25503961161,21206896715,59867893837,64162861135,55570829393,32174977212080062009426,208931102888019,195736424386644,477245765029974,472846644777047,490441517404248,552014168559705,486042931925082,490440978436187,552013629591644,230925091967069,525629111111774,512434432610399,508035312357472,525628572143713,543220758188130,525630184984675,552018464051300,521231599505509,525629646016614,31947657319,33021399144,31409672297,33021464682,31946543212,33020809325,33020285038,33019236463,66311590000,67385331825,65774129266,65773604979,65772556404,66311000181,66310475894,66309427319,67384742008,67384217721,67383169146,60941766779,60940718204,56645750909,302267762492004626020765822,274910391472255,266113224183936,266113223659649,274909317206146,274909316681859,257312835670148,556418657849477,556418657325190,556418656276615,538822176313480,538822175264905,538817880297610,266113760596107,266113759547532,560817241297037,560817240772750,274910928015503,274910927491216,274910926442641,560818852565138,556420268658835,556420268134548,556420267085973,560818315169942,560818314645655,560818313597080,552017925607577,552013630640282,30507002302834934255472677865918621,25962752060549764190503218990452895,3723878398533908715133967536289,290175846595386507745562787,35421892403824187412646,295012731564574974149791912,2525699939344351588941450088624,27451673835331179581619,295005647204103767823323318,218841991844292096164040891,30506011840789485172599468301488316,311907879299243541086212286,23909610725211147210943,2416152769,4026765507,6174249156,36780085446,38390698184,40538181834,44833149132,3490025678,4026896592,7248122066,11543089364,37853958358,38390829272,41612054746,45907022044,411265941475549,398071264547038,398071264022751,411265404080352,411265403556065,391706724319651455163306210,31289353326164871090403,33650536567599693697252,394124871286943072905269477,33945864629959086248166,200133935993063,186939257491688,472847183614185,481643276636394,468448598135019,481643813507308,472846644646125,481642737668334,508035851194607,516831944216816,503637265715441,2525699939344351588937154498803,2357267556681259372349974155508,2525699946428766109927489310967,220047817025446136090661148,37635807919851809476902,257527913381994995692802458,2079965361398734984301899256220,276870726549865660946780574,6302379016025378014602498839809292973664772423039715283393,114094936515,28558900489821163078034899138744772,473913975381508598435877317,2476177510334555939557612818886,2297839181240535331792960917959,2367220645020199975997378335176,295012731600610359648588234,2060145022143449308805405741515,2476152119350389026202514690508,2139382855178826834701491671501,116243075534,291385511383846930658562512,295010370147117758516138450,278084965896596592349352404,19797493857452180284986300823704025,3268312835528038054057002471899,102286266844,113023685085,110874038750,112486945247,102284431840,478750269027835068952154593,3723878398533872666537954611682,3819501137640591844,2198811231504886504404969624037,113022505446,102285087207,27747218134252147839465,470287788290532664729211371,105505985004,102283776493,302266581756288517379789294,3763492480381354750471275680239,111948763632,102286004722,37192671763905632932340,111950074357,2139382855178826834700954407414,3525797111177821447951515521527,284125610047548079492993529,2357267556681259363553881133562,1881880445346907620353327534587,1733320387077744279796490441213,34536232493505190302207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 814776697958334042548700705816605311156138288459859169601226359303890553783829201203490709142451388792397016497871392908475195090532986335435761684453175053743032729566903000603485608669980846481891248464631120564495271260542182081060892250526697049920583679343909094968155711629865540707342097630102100505295738428114007441710764813723685147922424084864844194955201449901731024137940985763418879026942541720748382908704426540913139635629794592219890179772376218810233018889979050860086496378241235729209142434063659804541364070356248372987514857773497452568098023695849077880884178319087359896481933297686491256222602670019057087577382311757267803860973255645989834692913193420418436739292044659739425473618775671759883929415698286124732941473343754777643641734567095119939975970209636437986076800649493415669881901155020642680707025432492719456026239912440250335478827793451793547683155300017869750294555327728538109096495840815522029759631763036334520121046956233184728982042823759083661197109549386712024246565729838214380011036415269911383643467584476191138863353036324952622210694113802454342272911914688765903247017003342184174856815328387359485079894181022483572608804756989859378203108915256633675168761490518104104938090165212699931975913929551376583491655090649160368569139172967926310832474243409748898009255191298593445177842628838390273044112520717907637528404762859310897154358794659469822623325836129189537174210645906608122123461972895260402040300488939010776378167935382753434215690054072802806485118170665080646533018893178954363611753606327549184268472016070010253716091954547121395093211226313177906332439905127564181429631821368649924238608255052891689781317898192525380435025360390949459294544885952468657917180898734358111944402454004925086373631270024433190435788469391968061275822752616670500122748470318955278821056276101474391442412062975508647489263620127839042410546638201902868212197404253445747520117327904166325129694479461626910567244629337963952669627380160622554661748119402589527586663473404083104596073096476154509323840328372717286334545065197733884567120537367679964045818321089659092906499009891569827104583483473549294508803666733088609961643503773322397479138950068747670363671977772485431715398499184405288405629692263495716320105527867523538256269087960655380325298872451281512104834491124472855914643652541366906587461097125816534306635416915047662708212008097188564961825893892070398143634015472262104248859531333787942859913141165125655248590693959415555143066769530809912124407738054230752102491806563455339766205631651471810188587668257696195645386110730773363949723615785594044722311365773121994571978415738724607444761593765919580881974910173001306639322616753149146247367805804384521582714562827219505556244336213571056140331876408849861023678731953783370471838244457838105526738158697730022668271266307562336816404091009399778809824367225034159045579470625928690950929380746547102945145326321369196791313461078371454743689325644702098410420593519889265089111475040386701869065605234996194288114167254609304466304614087094249299505927573554155205558107069940042504771781992103491018263521050162609887511820207897733953703075553081405485954091137623517307763181967902556062177616517432735948345146965262593489209359682821838740117738237192674531364639467722882781701699809002527556384859463659778370308982544625375133390685160152926797735392517984287069775074612854289701056892741785178146754752919814220936803110840729416683105678203099004751892691482178849732515074316484950978354711233533415835919706619993237110884445631792668351548275265665707000901984481640539501694311018437377796111759092512917686350898830517599616741852150181858300173566801360616333714640126547034091154183669411451111477071516281306223072800949216479218339153911864555820408451393950530197993657695956108290)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1733320387077744297390018793984,302266581756288516842918401,307104350853677382780359171,37192671561571062813189,101212262918,308312391481982579375968776,70456386216624323759461067773664432652,23041728506159402222755218484400653,111946928654,86177124879,115170382352,101210690066,70457359891139638563532955323616924184,3733781919438559667073520112155,101209510428,114097164829,115168154142,37635771961429442105888,227305210955793596409877035,3367345621852282965716307153460,272041074794409189417456181,3763492480381408725488492253750,31289353326164871647799,30507002302834934255441878655406648,1747775317240073441326516306448485392192070,213351479155282403686396023352931914318,3763492480381300654491941311056,30506011840789780536712618435154521,111947453046,3179170269858320935179512320666,308312981777792943718863517,3179141250915274771736566305438,2476177510334501825987165655711,3723878398533818651929728488098,114094019235,302259497341767517918794404,305892030166741407243735718,2416716485041508486718147039911,249922448552422044946299815446302036651,29856974723799011120428926998319789,37339633152170875228847,19148902413385763214680613261284067,30506011840787714231125196656087780,295005647150034184015811301,3179184781248341394178352878310,23041728506159402222755220095013607,34831632655246777520875,3723874771756071478709736739566,18824344290380910050531342291866353,285340734711801393967174387,3723878399124258614864468775673,32470161148251430589179,454574999821002989960434429,37192743713720954688259,3733775873481043792651267216135,23909826915584906826506,37487062855415949398795,307094609207254655806968588,295011108088938300936131341,29856974733472189105270564448539406,2545476756236518946122540258064,30507002266568192810809319411684114,35420667275173707649812,26861378024972473799446,307094018911444297101316887,220050178208687569570337560,33059484033738884518682,20122527447360128641001240997892894,23909772878986988360484,32321614270791040504614,37191986873674107360040,3763492480381300700669818606377,24339961183164980600127593654915882,37191554706249824998188,34240472037204135482158,37486702611429177889584,459410703171527897864082226,696978715322085037745663754617523129979701,680637185043761743939122031412482794525494,270826834600862953365214009,2416724951802412891149093475130,2139417916241583265555371266875,28383405286198633194699127161606882986121280185945396047936943539729896253,28383216515554290675528226314975723037031942855590440046288223308297966398,28383216564925454148428238408784830886921555787680965134894996370729374527,3464772800010090798134890780454487297354359563662719745311416196698944,3464731655767538335415502019614329732684439259861991556460812035855169,28383216540237863469727642328264221882641669858180709586843173384178537282,28383000859020829757763207955965909032751105574870968923893586330934743875,28383230035024755651224379158772699832031180712166305039916557287155471172,28383000835980953470409868978855026879986553758435059721708374479415972677,3464731656370458861085123477825104053494022500118010376866773538345798,28383230035021742102923031247770016401714611503685648381650174453354500937,3763492480381408751883483222859,30108185147923100734284,32173968282603196322637,32174472685761461818190,27451601799733551108943,34535655966782998516560,33945288098829181195089,34535439789602838221650,27451890065298370401107,34535655962384952005460,30107896891158669955925,33945288085635041661782,31436639013189729227607,406215605132538870822867800,340930363831959589640278873,336094069753274360757031770,319167042423477278177629019,423142632894712303955415900,308303831273901293110203229,253902021312832249476518750,3723878398533908730530352501599,30911660032861337989466484223644512,35049271596843900279592537636475745,493257378863210619048629090,475123491568991181428036452,106577564517,106579530598,484794898125908214825685864,109799379817,109798986602,3464738238589334722083781194148977273236237026647707043002532976563051,3464738238589334722083781194148975943521463411244194049020738665354092,3464738238589334722083781194148975942385648473439700505279692593337197,3464738238589334722083781194187089562945380027013541450938421156418414,3464738238589334722083781194148975941817691419235741145737783564145519,3464738238589334722083781194148975943034685580756553958846004634489712,3464738238589334722083781194148975943196944857585767322237582644777841,3464738238589334722083781194230645705911260150336853400689687487484786,3464738238589334722083781194148975942547907750268913868671270603625331,3464738238589334722083781194148975941817691419235741145768572843103092,28383135650523830043310335542557630247663246949879574383361062498548487029,28383135650523830043310335543271254094016226890408717368085823263563748214,3464771151894700549645276841596026258175630777498441338515053190484856,28383135650523830043310335542468410927333986271235063840222180556120003449,28383135650523830043322308530371888616227309751461037393506727425274188666,28383378316374719752054313219339560087344093721901069988564421620408423291,28383135650523830043310335543182051113222104397842574494995225419493315452,30255578934535570723709,34682797512225863111550,4863988760683451265,422933242207781008303216469111402896167243443522830114750934717316,422933242207781002457120700467461962673859602114559154185044923271,422933242207781008303127249791073635488598932979691232808775095178,32470161148247404024716,2505892906980683546669371757453,295011403236843491831714702,2416677798529620899475105158032,276876482852898319552910227,35420883269812655395734,307094610216195113294467992,1306842482524108239716125168009110086751146,28382569432401035428015397409570368902341288487607522235318478043272352686,2228560484715782065343349691314,24795342688717003559860,51629113476088369494047439813834976954267425714925339137020861,305893801810869576514278334,232514647168191627649961362785050906967082757017974748303245029380133722428357,3464731655767538335415502019674221424645981236682881795299384759325638,18824175905145320743450195210146759,1263263743250454872051976515639650382681032,160190553972032906426717360315836928972,2416750342639167902335458448334,51629113476084348714235189294843143500485024416874321845425123,170826325554774175439940065025360827368,2476177510334501916163226276841,3723878398533530386369204687850,3179184781247963065413590029292,718435849058363668014482546167003976359584309056803826,4716004358564991240908430455415016683230005718528236667755514730442737573053276890207677812363537108968575999]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3976486431880772367114011998159463643366142033580996153054320727888636496224606980152081816210846549299065319830273419737527473705192497807237726384513865631570503234565553934091183241153931933279811745412917436544824558913200440228208868433930900127182214012013547644884431849329735903596107293361329471863770985808558625837460889267247536565083934642760813002084742585452643022162617256453563917016244605655098877742573548136030592584490449727246646864334459654360093958544673462118486880361859727635762603234746893391601189979862703584824480979816783571995480630037848351650323458560588494906484645373555798607651708319712384990303513095878233143876060335875667134502411527096387225147491489060406719309496199827595320781756586225853151611885913614867612076777260898569570028851555663382712764674987589730019399298216199050460102056521099699599290942973724110534934843825244415866811333004271795768494520567229074985206917025759444977582038014098117607768417583106006594795121765328238083500182559180210010638557924337134663599900967360633743817622389448492952669759644299488901732819877066727962577055076241360136267151934579668884414964399047256050768515700622210506473546770321981863419771072074077847453274409344627433967808926817860319945304507451314515316846424696235103652644082603894426673790164415610493816714251784786871391262571614488977863021607439074795593024437869780676866289701620022359218031027241772958323961122305678721665240000620063880640535538317215707186023233904887496401885199419733552726547176378766568967226375587559856949603972485624412228271133037555815572583765056280825579019277453082521502005081919229963284208591265302615562812396654328409497503312301704285270359205243407957324159289326987401754312299641211396496818763977376881308436048282138776093292016366014592805873013479709376235955013037787341648942126886931373621485159640739544207726855966422916209588744824199126508597463579762246152192432891523537789069311236993418368101918826792626151196884688766728542039305616652615612839620753378775719542072467220297676592623968150575877374031876472800524919542791293060609478683608780287045411988606180982519562325126304837598344322160551295823662722404420020338544380301954603770701921263164816955308780737550391277819508162120779541524380405164119708076380663900154350360807748119412611190591540423049839477873247041865549417291349145516822016951813545354252179910833107397830638255567742861533688452575647291581543557907631287175925320871914562969537967849475279255403312865366282895312912149890586470568943080750831164049990218046374282610760600503058085780736260387584901834472819442480241049566608102277600986827768384577861755143786546577298792274470486958432316295128130355175572022574311880404458863812126312839376925716005386908407328154827802587997265803031791510021866247424871993476428051564187076546732013715692571494084389069800162997251560505300209186045509121386513822546499842438959116798404645668105695826043848837758421330686869757771460580585309115193807857647192947046350404939919670100423874644177638012939245432831430021889387857414814433530653725380358813384025977303753091808400171919591916586663207209578879742812211776724510038537138724391690828564266335923133371574305365465885910217015208581351660868063083566505256497732947035805971020058993041968525696505308496137827259696385833804267548846271722448539604007018832899283778048876048831067967881586497966169178167750066799556013455848673640739990132964414821785744268304695225895460012781815671954300507729556029154261472202898553396618470289833729810251979833524815398979574)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [35569448322215824233473,232516966451574577678677336791321974199480010279672466062211098990559982687234,1388511583707351899764328698997666984760403,93181881091957907674447622463083922626300694467685,30587141450182345047163192283665512,285340734711818994744169577,1047163324440119480899013240066252019604793722751726022209721918597941256643755093085454767212,8578361953813458787524717125176905863163018450626119215968819632692040377290867233432782739772529,28382839048322953546520437452034925805617939595062020023898798159999964275,15603949493766948735736233307500451761966470945190070779464800171106527009714799023221,4716004358291584875865127055976501824625566346344806953871140173869679563376443470304581888618901925765485711,2060145022143449308805405611269,2476152119350389026202514461958,2476148492572930182314990343436,15603949491053734400653280003210181819257891584213614218774188917663365860876499195154,1047163324440119487231724579317672299617463177579704773417375351603918743353348329707475473683,2416739461273719756116578145564,1904772657233211400900821665790866787689578108667857642304644818957827762033694053,1047156361125489342391395143883309978607295185608644694782517073200815048229697546931170874759,34240472021809630516617,37488252071820866033035,162184964378319165392880931968048698767,28383135627484355711147419197748241571782545756083237672943701919882188176,127827493529714575339629018605265349981644486053268647866865946134744122146292340878120350,26043881732822558899625518589285791,1388518230334891141754245783858850551535010,1747849758632296131444870512373289914373545,38633507703124663303087124821388472399092829618915884997650101764729656872767777129846949547474836290825184253357,87498607353274290190920702135848718194291567138217128915703103102745488654670762511576135737786930615,34240327906621554660793,170825351969353066617262319056726955468,127827554252935225650844418564915675312723247476286572044065561059202134698628212774049235,220051213280179667255104980,575684125701257984921563448417268010958967020400347650905198134317223574337301463395056737703901298333178,103082768767351757757310384711192964701117096923554417124589393385264684704716017745575545053622736383]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1076391524673483692049375097607794079599361627929814250498572468962582070716335071673369036834836219485184817313254018354110291874817266867017458228246681774567896173957184404470283109777693535635239999878711840976451001526330883219180156711110723868995095646877180818931519588956827151119555756082613216899492543314460664401051245409099165138158208469133183586234506954186113850667479478411317153234484438362939451516562811281621700343231415144429965313643423984334650214990753023026243957315485937026636800205417115732728110031323305604182446352773528920121414924135647077126295552416237127249202333037836032495732651957597227477228175564486829134638178006019220945173846475377943197436493874849176173346613922594201601018766493091016684579168554673252549566087951469869225778366935724207641638856485255629665659015893281217704822383608921557834084451066255488002440850721649262208896923900116260114820103217335209007796921373526667365345779281746187022975588647356034347178839328112696998557234102101491968300356400838027321133294705872711928012082517033012807857289024108950458887337427310500161746505962642236819350996128848233617356037374214718968341535739409834346785526325030934783697757861729769463233043315726317086591013626730054772376027520464935431796235466267433467936273069834421736090899361837579466524083315181773455541911884686986311351385118240994965730166419986283888342837567189434746594922769295720809544360768773512797762370004793248166813559037810405936942198526349911456703580935499825513790514455422132814146437133151649459217406261613774205657455151412361821243756945581306371465482271286608607364118085171563562011743313736802733708641370722166680795416165904004503792008715669881599767823315298800590368433179561084244148280301182985752006546492360241986451963629680326024168465529337725852980714971912156126679531192347898527990037624591975543761594172209266682970014240972542035031146129655987003296412737443576801309661335042972674081630427447022654635972803502671800416895759697746836124944517670266316818797539026658889318878508268372558191621900121588626072932722978602773525240162187875299066138977488605785302857446269646975278006864788306511027899887595489823087742666915301656691301452537707764506497300065068024162229781360584293783252735004567742329189613167881035430479966157286778091083858979181173200018925121301349555155043256735431488601146402460346254558688446433454375960571785621355841151522020674181427405647575148178045730029579164967722135282715567461597026179624956301121276215829801483970656798733272708647825833564928940887971242755640455510235274532187983365463636193356574352887627556339211862462551624693956064018984517167032574783762346799829835437391778732930866802712874339357281470560603564083124881649202864216972416652402054894850774005349546451860665770731657728210465448624823621543882039718694140421050044702285141729197354793945078082678000801703363231565691207749968586196630203731819741972901546958)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1742414542274605351886173826491095222064753,252573927969500865507000674673435219571,15603793827581151488567634486423455985688150238083160760525916370698190268450468271732,2228560484715800079741590738634,455783925712684010339964623,85080734133505068915752721102109677265,38633415945259605038981098820415603774317402124665339901197161104943933891434537158097765773408488278661239052100,167502525477800362327216208234809530235,1904759990706455744704957135755252256311823154151653258426190281308593991019566974,232516193509913501086526082249861668419137952718214562840557191675697079162812,1377629194593401295419422526826369738512320,2416739461273719753907621894083,37044413121220783445956,27156778182317086840774,1904761801282985376354298827199508835488975378649821589663829485682348796368820168,2525624985795799388758018594763,162184639830051325739460439622682810319,70273573921379156396923864169721068871965376770923016331932916605623246527203753731820100365367285714,127826279220831134570259907430324138305567524650113243570665380563478976119624841921730518,156867808570451336551385125321852721111,28382569432401035378975540101861925434874183618797628359518821735350573016,15603897608054467796179531086502089660383786554330122889413675370740255217577456736233,8578341580468845375899061283981288396758357314634087413551790819682701760759858965164581238773744,2495907170412606765467393038323,2592648351365907996864916369307011206910971002771769147398806603306614825736195556398804599755905891963437767753659750399]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1247375831746728976792813994053384473923002974963141375110259314572150034280124194849397314278851605173939991745213363121024780351663993895001202962086425179146232904480597081422381310657001831145072029866500787086552046079838966187642570705562841235867656755664772380811148063765144507884944927277204789165358436673287683741162438875647588850249788688203020045230355495638698417272235573269706221673996062582158903836059317012818659728693699489032037118817292175765096019138008003501426916282157108697384538024735144238204114432612659714672741237372852159166194138600789881492691640621114001450654169220491267017749784845918893810201241046491487944240562861572274073765290966076642123589979628119581740495019781528500764556828119643905597203587234552684659532432646109882427074560114431133931941030590056981822868431765853854719959795574219153350933965084479755693269162596226216621105621556018213879764733269559228585054838566249888479660228573375674450259720235833909905859191991310218019957261400333152933139429393423195525162758124799286835370921641381769907880778592999960329963278068276663830300536791276551345873467851838812522124712025026262235604828792858692892914475725814057795995565304869819585498287788462055137583951325628849583017361327764111370863570017757313623330918627885435878953852434531262609078287319465004144110247669456931137721186993245045164859530031340715038595002384481314898250086567789925272175882653294375783649659154432935045772341130554815918822376082622183185794527270439325693378133734224841191786489245602003238044643589189009623557799831190838614607903503297425738485731733509402599499742398294222403560658695587680677122375993944412378269850273441599367261523974413655818289146802773773816562527898659752674530509077622651379054829296821039502354353062548254966978089311856809949594828924735356203469657123317040545307918546852239356999357242629668006943718915923515962912800092880033333758331398864610036902254196809729552515915261274012930905529007421500748938672349835482137782888852823286166236911078964411834003047044030888325622689476503399405893655783668149126654466156934397295557900080523559152311779877227941809328136129728079408134093610968394812424695881156363607251070917600270465042694736277749381625762918387034537016722592849970544675603381709674488730194339070588057044515290017804993653567237909328930035472484478638175970946988004410608837907044658677397821900367761400015128807557029212919797713497360395315902225772220823989916638392197264374292154215630011581887022500342458354635259211438542515521229747964113656933077782635808526029466752701961279893216092676473858458088044226664714326354582977890112882142109091121589925556562341331663862762200997045167865946580024657803687012509964135870597886539758830144869743100919862369419443850460170056863146145228837196305790055246253391257736277230434187061594944395042166659197490833337552267055366252347169529258909743000649316127148113039189871413)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3464772800813657899979001335112403277653548846296966159810843359746076,2476109802223759500195002423328,308312391481982578569746470,308312981921943310526552141,2337456890013122228009368131930,1125555035717727387621891896995810424908734679542143335,264782796933714012697237865,28383324403065612925601328399641316945695550868922676127997704060632209781,308303831273901288814614902,2238410805652363463629657446775,295012731564508993519982968,20528066698291410520885779509713279,411048357058066173695498626,308312391481967185406957955,218840368692951995351570824,28382919947911018506029061862162801411791600757325080421315349655323580809,304684285551311819914484106,2387020430027524740010880539019,3763492480381300674281539541390,32173968282603196488079,34535493832798366833040,3464743178317299613007003731909922600361462063997654228348942632786322,15603934659714324927640041216333123287754095745072253263973600132667525905129073973653,2337514919485481402737951381910,31878856399621913287067,28383122188653055271079028411089791592962514935177014756825930585519069597,4107742508908419486,28383081742151639113790470513577550548195425842437053706611034752130390431,295011108088942715088804256,275661947511497510402857377,1904763605896028688919943226710484530376882091728712481936933943250687766261832100,5397357526731373475494443725714463767805499814,295010370201160965587343783,1904769037846783552429079752419841198485956809549718755685259913949018863222823336,2297893588806168727225953851817,1904745514707247616794863372770362924577506355628306925809378585468017645745772970,232510008857630795804806853979089233350747773397353537433238906229258055489965,256315592694814884812986800,34831632655242214119858,15603867963470372107272188795869712388625227905700805198657133034084537904334633867700,28382919947911018506029061862341250929522811622580689479446287813702490549,35126023839124121131448,297428959638095568348846524,232516966626835627596083059444550420940564379168372867028651820406588656490941,127827372061033956137153301258711489497043732647263805678680084136800758667533272547760581,295010370201167567220513222,34978918342278345529800,23041728512206245164304390127393226,25962752060549764262578405214034380,28042438110221288937938,35568511494295473494483,227305653569584767202826709,25962752021863400093072132722432470,272040040677724198036314583,232514978681218605395089164104347411630207859386811281586424034127786363754969,25680714168521618856411,15603912432156651038180296352550454839900801653340792872964546967582000244516822358495,290167582453918325531744736,25385314167316786223586,2357324384901662488107598420451,14929656121781454110424799922887142,15603808674302290281095473688742921770917102654660367753739821556822547928306183739879,295009779833293012843764200,3763492480381156550297638574569,2416720116099134423836301367786,2268172147088005049414071228910,2297859734160186512993977932271,15603912425822172838405515913878057868786943775181997703483730888466589815493532490224,1904763605896028688919943251245377864514321458960678395546763492218741436344867313,304684728399169200084916724,2287990063768852693607158782454,291386101481408735602809336,20690514167402745472228194331531769,207960034568794951560468986,3892234614885201898028365322748,273244834714925284021344765,23041728512206245164304391738006014,308303831273907890179971583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 301106656878624047106779079823606207139976946639271256405947931872706175345164102234664013001433954156164262424325710981253984538573994179040077885698192494660520646267736856722014989377089786532474259575085551038456377587023054519752931135207537141852979426119402091094063615601412552834025603780583917803907270420467851288166012749710918337407224584088735265436483897385994936394769307981396511303103463004907303211737387655572207204192380703514944051922708879147945526406357731315485602316905583593504874293331994375432207570682513325487729133697047723165980380832164054567450520126703118049911313044478318024216961774464707278718832502793479289530684546487869286138664204427302709976647325487206363961490793002415422687535244959472679196438798667107271352376859746987324945713098659080613036022654618271667064885404306161782692383635271129020320102169558414283410357374128043684771818973332399017457429737769314229838872191255409283254949902574615700665332661459781218167331656760681886213691272459964124697300986825300515270694977950511888235835186260574521970466555625610005050016698402100425737534539973922822001910615866371274456004219552071985929375866770848934887743651034264104087645651396901756328251330509377565712414279859805548666464496369374285398508706150385487754777460457038118159223644844467512300760017011814377593027126580619696837197360086417994870018449853439544646311658785897038671879705139571889421827880293704973713064473577852267363322482355381839339663425698205124724151764102984354883751140417449328486636552016975484263840462758088693337560092227363617252679687854120402752810617703450638797511730778487362458448274633067650561488407291539249654313210125967597102762983843506678810359907993721754407747427446523212107679483977338056646875851825269765336730113946839374213736737377632109171488812857406490558608226462381107500722915954161614418251239485260926249034397646215378452209037497762286933543914655186546796585786902333702926118170848757888251104401478339759266625637175742160807556866826106326445005184775806128406813377000606196053044462226296319887415620890637185974391981013073235094673424486989307964063714471927958171213264956621945034859978517907608469078807474581193594908628337866547340393215795005520386917254958023358794785960927050271548519198390460175829679126537179656610265461421598862490973449637352187188758876985601548828633497590075315837720914645383488523157106803629218118527421463641161586287065418499058018454781718339377167895165033258669693679157671639778305508758619062078903121948182049241379258012514907298884661138993636422373200392629760979264975598425728336352026961155314761802486307411260336590807360193685074233829641546471822071198091767616542904555352479688482539635541393354714041055983410871912599264591339259175395834353419460393156889919690412140544522488766951744809312624889712631089125262207821274627019383116463189089330280028649620072080971470694776082102193169618015972983204517413224989769803723451179061638577894501560821194638269472166217992322728860851043170263370085671264865315804701285978254342624458135990946219376763472099201154352893290384801186425794549598346501422973445531318464020576365389045001606168243608729750584443226919501400171518573708467148584176861732)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37634727000958949562880,304682365954746121257392642,3763488853161210035830299433476,3464731657977494985058729170254001080044922722427964969953386124188165,20365421138231644363140675460995591,28383324403065612925601328399864324397680857100338033310724187675692014088,23909772878988867475977,3763492480381408725489834433034,3464766209354373351023641829497395071361290186474421571395585607375372,295009779797257610433042958,295010812923025336249752079,2337456890013122232409830595089,276871169560019785146931736,2387036148129485328603557599846,696941492232277942986023552320022304397955,229723357652873638582655641,32617194543530491058842,305895129976429699126925995,3464761270430049103767539044992067438473078004617517941574386408397560,28382569432401035133758294265824776631083757667803238341285919554160990970,2337458098938887726866921724668,3763492480381156539303864474365,305885979526585640750291710,295005647150023188899535616,2387032521352242679496432884482,4288379048182855850182652730115,2476167837747515529981718928132,270830670784978366701148933,2476167837747515523384649161478,19554233678300153756698561294375687,116986019511631773278714811225905175305,23041778062448813709110373809429258,391706724553847431879596812,272040631477986096472169235,302267762492004611255802644,35049241881443712377145271124761365,285334093019179959473773334,2545511824531678258694675143449,26714002272539253152539,295005647204103770776640284,257528356446190115056556831,227304768017763045267348256,3763492480381156523909359508257,307104349142302925967629150,6302382002602591248637175740950638689581481699034490903392,3169263123504034417097611058018,256319134469677043489348451,33060384707474399075173,226094366260204621716724583,27894846130026611874665,2060175245436675758910058470252,2268149173217337386396398394221,308312391481989175639513966,3644784427818549221708359277424,33797822254624552360818,273244834714931881091111795,362693684952237913229597557,224886916558638183954062198,37192960029470452226936,30698553024673011178363,26861720371111921392509,3927605124642085758,3464736595495503226338724557375275061188868150260252330635634779528064,37635645810052944599937,35421856282648058960770,422933242207781003918622337801686571613591344372771910803161783173,31436639006588096060296,37340461887071689808777,28382569432401035133758293534761720310263516166902244857358738123654077322,459410703171512495842433931,308303831273890294772243340,302264220284781502705277837,295004614078322860752018318,272040041236183747312163727,308311652477198167364377490,291384329711228145885453205,264782796915679820830972822,411053227052551430178741145,2505867516881275698350313872282,2971186667866548685143282326427,2812711000024906160495431031708,2812711000024906160493820418974,10142403270453049909069244167625631,15603845733199373387394650901474766055664768414044193281037670947789639106758349593504,169496854308714830139764693340192054177,422945696222826297729865872067576946980123755951971494847639886779,37339633152170874706878,93909598655322208409658513410066911014719333505988,211586961295173613380836293,276871612173775768615230407,226095842306254599969643468,232514095230718042816603268332136755097727349629593888486025623246438319168463,28383391801286776882427685944899985616309603751498364897341094233340025809,2268132247813176961412035648466,28383391819379894237933287224691344328801410254649596312129506614220594131,2139417916241367092773257386965,2228535090779325331316591238103,2228535088418015971499210841049,1904772652152959914327709967236985834750181721399669282753645714826976824554068955,2228539926335264039821157899230,281713808976379604833344480,15416364608281867225941056737024993,8578333406461763827907309606991767557966542737137033453702926048155310036189640995443996110003172,1904759990264393469582597169992775177411087389008966541625693100584897612597861350,8578105257437525021980172196370099924281552270620931332545725257171106024948333588134007183154158,279289906552890390252821487,1047131989433291628659688988814709463413275423659781656804232758457954414260514996269190388720,4715988672694482493111228642525414780435331352052847176728765248782698672390516478454317811784892220202458111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 243194972711034096118736316254327809146652823508495008406946840351010032842585123728378184238361795925632181696540347665541719178519508668800812732844051047508316749085855897785801346346607007932890051831228966751447961006491985269329321940186310797775914446263000646200677707050586343702496027678452642504193184999885799982442878587697004156143541690972760300733478242989535291441229149324597933924107150593447615971722805440166294846978216772639607904732457817551939047555159628499148470811367264280051382694440138138228897756483491573189606682494256000963185858568577247364190315909365403846255290338363467145386764979241843553761004053499233175801729472373795810268890760771393012474183849550857787980059291045024071421952405195905587400543647851510057858685395500194825622137778706612396875421147595769677206744058910710058890659064568851208788391501103540188561106363469717217989121741012605956311304633379453552020589587213535443755765082660215418934815729383476752136885950141695139994252819485981918376756824724213656021857513313652437902401603293121476480315183557086144769259604578329267161721045540151081250396236699512977308655143226077828036304848239375676361811739427345962248576357574629180039709948394348563433009347659088487210364213446369604446860515825241862769853281527397879864847101840943155521576045301859284307824781805635254412623993427051791001385203066434608987119833612710748525232508808049819243588648803237881795997678675263903800020767850100208879083525724095784179565843690822410737817108060935823026767020321718618530775679859579270981320478481555781089667903530994085277593836279456540956279411066437461079062204389937406408726532578090476452173389987016801636196168177812365795085278170884181548724852317714144589167581628852759442175099308761638141436228266511821381176911359983267660449858446715682143456418896478753427383001574730483698167497768997626745257851860914650725713241921752972358791744486347420220665199873723611640604186166534886428806919055130930128303256763014839996250762153754284112078234684985524744899250389651100427580580976622383160500693078571828560630568386582364348245317018305787711850153895455461217009826966562625807908226987058643376592789922944774011650658343966369725422184646447075120670687715999774328054733449218456191015202523475808872462800173633591498770675755306021640026584274441221624249370684363688302586780830447624326237353983027689137692665266996723189042283795601532844902110088005951083415902241884155896973881796284592901059719210414134747682488415675854498498674436949435474111098345145770280727744106253272901896968600320573575758717365498796592062944007786349438377390166356222547987043656087201658343149908897415864261227245309454935259920000110069759219126825313491294022770685438809508834190661140221225561492632076381309602764248777544462532827683059360532638103358381435696225348860989150707516455791029545098626213834149728588786325576933693708758167592963498482741077346637862348746919052759347746699535218553986281016227106122460605910288335538541957314289303265641809169348427088900650840483085638598948489135747073793141743850278757940873317257210749201300652188041831969634662854689427432936500460295511668454295199027246454701823275525486966018775725011064220737719116687433544567554909154723631992232)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8578105257437525021980172196370103215491607737331913175575653370535436643788564856981620018551849,15603704888400888007848058565004089233824526660044694674727749694899249949662300249148,284121477454383237738667244,295005056854228226041060673,2228535090779487476296339365188,1904772655134581736007901301901634021195404128412692395135894777870788079878315334,272038565226472660842093895,2047298245255517294055790867933772645670216,28383324381666621346768670135231385187373124163750029197350958794718223774,290169648056909019190173088,224885882910287967639084450,308312981921837736203885987,1904761801282985376354298827199508835622828850501841943651782521261709140027153829,1904769037846797037341739141280809891440606291394027023627266919366773681567997352,232516745528286680011229177175009465363906285573716269926737033963312977452458,1904744608756307311891630119693306212649618106773840565887002261675256356992359853,3763488851832612035582506212783,2387025266911683102404143881648,276871169560024181851692465,290169058301530614695239091,307094019488039190361251252,290175846847588086878772661,290175847388020042164215223,307094019776269566512963001,308310915688318925056417211,252572792570564107244555602068406967740,423142632894712304760724925,2416716485631804297076852039106,85075865751010491087161078162454322628,31365000068937492352942098678382115533656608210056173118382048137147948537,2545513032421237158222833753595,15173035129871096990182194249309694,232510008857630795804806853979089233350757742769581201131499048173788168363519]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3049569205520445581595369887750346746474724151347724990257529563729588624430641736716242483459687767048885281659626280783952329104002888663998540626950758920461734290088832720339616091552574747436599798827905168433425831452729443646146636130204788192785880185092438193338086260119157571706004560466363308764169821164601133351769021821649315145558208685881963147190302927518014321667998003930236388832738708424859318466468858107146565274226158793690990571908592968608708196972085267703693695466706228942653463185544271486900214098465433723451644390717958338322146146202121069314069057355642034564577286583915408713030677910675545899689733121941093720170823989055514920623694840594008785250804372021470921518696979068526036944519657423704506846180272425939790123399978289949559775171368910255650809725213169727727516462560970942356992622540601223368271808728686972449092621865527171857696457309022061803935412228369422584757043176317578703543646786452992415070293911991116606944395493920123322292188415058784923967997913566309023718084916818541188779762530100117730505105847364488220421438502208356896055917808675801979642435656916894777377112331104906614085891633430029148349211480326260255470513595843178716827313605363517001352791265721100005651803240088494539530165929319742700862260412736349040414230075533500964801281416551663716759988925252098099252991861229691523482323432291662070381684424485289175547042677881542223207435970921535193158640044546498994729452293110133249271003293132363812625091108778738588370842918912657812037642693330016034076268578366729042824555346978518084185132921236832952008934329560515881854101135553520329348121005781025799930724297747145926877048551564656864340930090072736668507017976290503255933794209291383074979592224211985705133041213604980389426560424289976236263614786481963673497507863405208593519685232587538339981143534609724486802730190876312597431183798057839960614641791669863044294433986654112237170432236933425667173300702666208092258958890834601542357214852396939487987924953235451764499122880818543415035079418233864938186735073114430859408659758284699561943358649367878653289687864544017210585874895050769954855614097943652419308533260289371968213837428666085749674881916365054235680192545230026462130577664491641012198764837576110557755412180256331310160321898074864227720908722021654091417289712344512694705107915341479090349740306789236104281384139199706718499296166699497480844627813534261192882388957907919232527913736951948084826224209195036543456335333488117624097421322779940491352918287587565749623077382823481225112689323750420899177412700455739281529579486078941910650282203738381691317444732575817950778354447508736592799767919018224078788573280996587570832893665741221361912277558064290705553000949150863369281572074890128179659418974005425682830987027622309017923992670180808900008072767139223633008530116738807428657917153469622168748861647119832807170871090392823450053740911463007186272425740047933714270280751697095252718390945)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [227305210955813391914638906,3763488853161210035821708484158,4278471909355921905637561998912,276871169560024183193869989,28558900518836120726630940724338343,253902021709162212166835882,275668145617477685215927980,224881454268557395223289517,232516856212355944298173590139610032074609295015901815656876593657144039874223,3723878398533872686337485446833,1916655063575693999298098441904903649042099,191031531319292801675959988,270822702007711306288635573,28042221911050895466167,369115667768272735874890533496621562647952859804197895268056710430391914110651,358260159402274342553930753652057071286708798741794092389357561929650058206908,362783287888107006437663995253958942687227157517795676922148873804959164833469,351927779522108613116704215409394451325983096455391874043449725304217308929726,355546282310774744223690808690915948446397783476193141669682774804464594230975,355546282310774744223690808690915948468185825467324360056658320227920188972736,127827128864247770848819129866738981843724971180896390330762841218832936242012512527195841,102809362398208021723623801242075056464233019435663832633441463642971611485684126945177888332177415877,1047159839655917738793526311868326543100672901938200505866833954541885828417135752378797203142,2416686261453242189234942680775,295009779797226828402892489,1904759987393132181352846136452166727908728473245709392071233294146127877607268042,295005647258153567938289357,218841106670827722264288975,249913362864889064448163078387275669201,25962752060549764244564007510253267,2208736510122649265711853346517,227304768017763045266857692,1285031179692375124935211072210750327496428,2337458097758224101335254605585,2337514919485463383940321648416,15603949441293136431171211838236373174641612844963231754706600021521933174312908267297,1916702915783829464412121803398435084115747,15603845733199262770717020536630314052267074200489704698509455218638096740061639778086,245181947256457745460599713604510286273749829341754479069574765046922392543028,2416686261453242209030447603521,162181069680249471591675178198050217797,1328587322982882755148254603392077159800647,33059159596418252840777,411052931922660649335398218,127827553823074277717698537966905318756827180371451090305941330486496131621972813689036631,1822439979614915722181572042584,18255842529252478087832706872778588,3464769509202726128686719007033840651269585570909402447260938830520157,26861594019615182004063,26861305789239030292320,85080734143412214383964900943617302370,1047163324318717473902930152525321553431722926057952146817407017181712158396332968954976706408,15603949441293136431171211838236406099350498635544173047318511453945799983161236430698,25962752079892577376412467714367342,31436620943808122167152,212794558696989164661415793,232516193536812562076358744207818120607595235130021541897098806028799352676213,30587141479201287606885084151324535,257528946742000473761554296,85080734143412216745436372754591620987,19797810805162119345026020975746943,233954513050324844248396358249540525952,4716004358291518040691864284711244057594631629012447181232039740291539013071033759211070060593968364433350576,15603867963470371945510863288408552414580982414400463806329283762975469437849623764916,27451889829973887524790,232516193482892670148152791237801811007299757477769103464724509053532632948665,2416677798529620899475105619899,1842266365418085122454698401724,15603838299885049892485474740092742808478921641543691620436392938686539028134819176392,20690434859441237424355483758337996,127827554238119267418052418617775203769404749393702622958203348805354243514487644267388922,89162127092199142172494022779491780127725878845439]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7924504489823787587399268035864194038263765054670174762504213434258004687309617399835120640068622644380487156331011938824293702875510679058453438826493829613711983650375921486487397162151749833701781918682082763630674631239550782680081542191058650571068112485416454853099780332793505889312872437147141804537637756216045446698758417417351275836505720697146826154404210316599613491361082242778018373206374531335439425825325627619857286978621190833404516422250698320136056108956597200333046653675662886400693645894887314081114192031535840462063217559835527282808423546803668334467731376433578635080776457035495334375117960416714277282931559610878548982629901435549432876434761204912809009078245361363042709391829944866373364358624337935348205320365308735125123625012010247932706368012523776885784256239968155432302192107693372478939154366391472019443516306235010575439133483491602687023126304812002166181939015179371866695955455620069721900945577898480692982348977621597002100278224241878406083398478776930240657732780750221582464974745168544399054577853126063772198234780125873353199275207372790545049812621913531980621809446509592521887788609921543835583025176010445097499663946423159674355865455700034009617858345545087905615337829034777895564779502312875431335121112833302890939940348001643501509125372476673965191224818745652803311179933354035581197617798024314001075141491430773298663089224075952459264842548225845207475705263002552571496503257830733516115327180575578468703108120887138801457014992722538083502885166784559723181261361211937797086950010177105383565756386909207346146038102212771878676125536140396429456273760906841988621626351569718100940552261428132583393005526055385878657508268704700638334726063499530957734831509734187968635720051176774351870634325517544456887390678618688192920905802151397741805287065853972831896949963585467615650786179648224191407017242539384184671193698343462232263073134620059026779814172606791560441443436667088762917685596272939623185421399527146552881561744934801351193189826673279742512586380092525046131901455368058647092448444803471030077649755940996773019453099211627151530719778754057071314392445848389052067927541810926137342861349042706864749741241253473538723300451056204428229730928241102876421621920791198909373838793515793996395847008871713906106012725407463510935679716778414525106724869556943919815993785747998320893017366742594910146065653408385958579365287609214298405367652149848789162140562785307197677665703727445278161915677362510306949478678098596663109101610432547866289934391144386853333881805195715186118606223807211240968332024197972434311252885323799514296985197246262753045133065286131271423870817050819883502047957969291991024178759091721393114524129259242655527710847280643117018100215894442573085388283820006760431789306352629397295777075146125739148625042258570058665180310588484434738266535178167073271956951370982596287351923740498206760190980713665896119261662922862073019805125156729334700872009918972346776618139056003029325752923031480499307617810697329315690167764048460600157297851620491617803617127378069583008205240400481401218520690541570613371905573974697092336442394603803249940630015471281625)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1904743704130610145358853324005127063065257204068016202651813421650176722259058865,162180582872692704464125499089056637107,31436566948994058133690,1792741509553738363145053380799,2297839180797813474023931683009,494463942923017494827966658,696981372966730681650517068007222308413638,85080734004733911041514707424098820296,1822452069758609631605758140617,127826279168937280679171362469052430590836906051684617423076010132729046119591381734170839,1742397262310660132268955600430562573983960,28383405299353227617075793105840937445082665177071042489100847586550391002,28383324327362962258075653574158860695269697315199263795613056268766191838,8578333406461278116196567546825331041080712409684582833984597714434228005566502975913346658869473,270826833519922070271467753,307094610072079925218615530,257528356446190115055902956,295009337021345646195941626,459410260377588336681722107,28383324399767171477301935868185227530050979143684309519943565273295921585,3464769509201966010898449526160094911144119017554327552656335763841458,3464769509202701608758065152812106917717151165962464547434983892885939,27747164064665387049396,26714002272551601185205,34831578539479455080886,295004613916182279050863031,1904766324853439117743180425451726347067400677587881633284283932334059788061024696,232515751690282841472380266269630113701245885098735970297925417914468779598265,232514205469905406789213374721362363730070266767582762851865605681186211799482,10142413177600879592720896649568699,1904778984532840080057147144708432791482404875383113067337939597672047309549904316,3464669120166142026010279329392952649954537654750201367775238027125183,295005499630151183516180928,2268149173217337386396398952897,37192960029470453768643,270825063713431874027037124,2169089789344289188200529371590,2525669720921750189604904673754,232516192889757386818106729189074704820102454527555457415521619285672824054251,19428593694909443601707433400172608407320951420322448001665768178462501788045932405228,127827554230705859056777085089775047306374411084271053953440968674200449604830062934139377,2436538038388404773580211790323,38633507703121108519955887061716851838317358349981248261308203903278958359352190395635945785830500467089580401151]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 98751221106362805297385634342593315518173363899111059301052282095604753105068013314245882709007522119288918320945742582999950673785473049829688818702466444076660442383822905614424955576189093969070985136672371357124954330350205955158179790240007661858628172250967035786124488576639575889180538021103238358913111655852594439495730019084762290651920136265245137660275472120444604033491411612310582683312314348305395575465158411047265602689507334250652631717309594212090400689498729383600757022696852590947683435947569580565478655584746348402504913225565651079289367321448373528364364840142529900028929783683407401218967548514084088485043804062556792616627324838061580201446292963296807853278973414767030786238711146177949916812825461054763022779007035883766230150040710305431659575640291383061228752666017542330057646481002851914238314394128830633265172859809170449993830930360173363975456921033680834653194419401184879132365434323993704122219016169939205553226087279153646306232080352207974362162193818033465908665832293866449306805969049902161852422202498461565996761004725482402078052819163832040636566868172484157172854496336429322976988626965175260087959727959132971900547274223123377559076934962616201152746496779071464663588101825191448543712125428011919930730411024313990153390948151689324342421460990517682309394441557038520682876714311940652752508193266100002400163143578312039291500893338033194845579243282770592518877063705178180951757156045096779393490196835379672479518923094119020559210831205788854493145909498171319767850094405989880222317568766214797048706759413392977746606288831787612237090288807368139268862704596056956766419841912237323902352026538408442340549922337243609280632726373449322131775343431175400046992061001703068573711628925123890934588199500101567734030801980217688445953011999829223215315022836877185450764212480515873479432838635857111305142051406077674055906861838057639081036152352786335408873082060614030229416068247535331880970217474677464516137237417926304797442999233881449417696670067113507932538593418212679167554659769823466160107857077068224352966349037203548725212540989187746889467387735556896688128317073819215751860610347319487593281468056911550075209841126913215187862761609472794909180766514589546265034822253082915179640273938268511969417381276333260805121456901898484790839935731824015565918619759080784258072358636730595829600268445061630642519238604218270094670928077086262870840502828138305410531525646027490329555835725199841671559980585483392692472865867015080201052088403614173102270479492867757672291836687478236189638603699822709526953629225714130211839909248883503479539478541859128485527593524703498059491379707666789055433017614184678716392180982252565463406927375986706951535429542648291634058540922049390414778688572824192738052732230901232442300188476028594886704318120667471662461463825743412098277436449482971076981497020148947170930511173537213377972978692573248098839861253476992146879261140475738148982131503999956303089394223985915090955257272675282519845257764)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1904759988718402294484734461577911850712730657744344070384507749728386333736346175,85080409377227024261376313574648881872,232516635356418543341043699210861366685302714939022385418649218821923869205230,422944491019293103487337637893145580841850266190237669648413664009,1916629816033358387354751075850446999298828,295005647204103772118819597,295005056854223827994551055,173989272391128338033192562452664554810959168325851818584071486893950201194806564168462389105752930436909122907322360623067177782,33797804220431612355383,15603756783158852546012022699851016956071837041177479979673445353286904244057788031801,252573928226992393678359754247381099326,275656339322847180016231231,273244834823031467629716293,1372180684819442497272825006425504413000518,28559841361732000181847616044049241,1822459324789465032247671530331,257528946796050267701945192,2525695110135119783458046681961,257528356446190116398080874,1881894954818214500703236727660,73926506804749495293337272144682156658050912509263289814131568,167502525002367305317672434099403531123,305894243776030252389770101,232516745784360092994474156574912227238786256106277153875775835316335598805878,28383324327362962258075657228046774845218314426909979179630707275245462398,232516193334612962072728945751104019959765226423325565182353923515692507210623,127827554186229027943945654210356866756436615000210427836867375043049678478884064306570112,304676020473101509591966594,28382569432401035133758293534761736642487413548747785873758241668224000899,19797741476890780271250157168894852,308310177638429583765119878,252572792154628343302864028767654159240,275660766541468859901911945,15603704888400888075249574553964907893195445548452006556078904182572627936579572114317,1842274826865426423558176744336,287131422228313050020020938382046339986,18094048720296773344646659597149075,70273941133789988253226505347937136389152296708366929606246492612772449971041705676081617149245694913,575684125634475777577934373144688821273714945218767822186375223102447902446249528927195368476066056152021,8578361954808348175442688641105607470383523970180012602862567318288947694952178838316453890794468,682516887889975980555044683085386794329274447714755560,4715997637963399187265367851360728220540064208822260308349617576897521647860141974790559124896041870822384620,2139382856949876410758161671149,14318385253294828731191670431161478707661415410,85080409535713575534448358878604600308,15603912421296173037364731355682974028180481695977555006849964979568505200482710365183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1444969206801317406746277281078535242876990676790592389307224747360720300895689104916863232006096889422979719305013455836181358699015650072281374585973654053832929704353799692041669937927343272580816332728763722993216180916972470440061523697025089623985157171393680989032990645921749528909647873668082210055848238951373231757482830832883304614816571240049800800611472409754300778255076933954647337804604086620281537461287219600557257230726126446235118473950360476090894147361567761385195709420739790088084453236996176174093067928313329892133090493399680283880094036969547545038047353613467057588775012409284790091434512087518577511992700509092675191746518475192516385331483188503946437760558619858729470573192166675833674403117555225279775945813281322100918556552274404221058929108065963335645242064337459776217053493827538786294783941994801870142129938695632937907003016871589153621927163573405172090245885545217707355883815087820357590041499479179313838324060968220743311402621125491416856234522163988057698361070107480477436013067177227512969869674147951538523134380553171970010186049542945665712030396238937955828378797650592482790231612635195117869302954826096325558452931262176380490066555185187749176832452214887884084129913912268719430949656925706215906197838621168348081005729238708920628683649069597689585072248425773335113362353390230833943783021767251637049190249222930439861816887111466757846922945527421346127257597532970869491720310832080999309367642504420663239572439845651231151935844437983752595880009026546334700838794624948539093239242391676590609407353756606878510614091225059827848360171544721306733889752658199966135824282562520223386671402248021549502814838492189538953399628421805418861594301726628423574131028016296719723352788046804394625949101864676196766995335790620767695696683941698495482274738908376930483226640415754828908797009420811210442524337864155457491571461471327830854911873606438803036329742465553048635096742845411636176001899677289699876248602449169470788017055301921708585446556338855779898143654308897859747879198311389415640859380019926809060206237175517083931382523808674440000140737367390427003775501163854757985694239862820095165674372256660350084486227866886100947550432479886935626419127130090462657804643465630043341122922739087130867104746127595410283905294969835376611947452406141129572186544817289337419166029261376578863143965857101379234335900304588630245940959877656966807889418400330018512115802188139280601964813226339263544931901234093691537375029783221829690367885302808936924510427589111207424100981589373800670238860727137108776077338985896614255752573347067517072542184186366482415156941117911641665751903326239841031649723872717350398418905854856145332519600126568241875658268395649863860853582837408672911564349362193393680363872119904165840495586183237569241494702115185534884802111507422660678761215828802725848589699803687846360423645910307399171610069914402168111002932453886380566245619563285094526543440217076894334975115639816110493750341059740480)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [232516635356497529568492210315862511291536822460683919993416907635832203945180,19554233678300153738670968645362920,28383378339406560466435996246573394429097614234399370874103847996036654559,232515751676801218415348668054637178516845996961601278344045457922881234052580,80427462354872499639150133709969991142,232516966707735206220011784946634870499953992283987693452856673830279394010599,28383405307591999215199904811755751618513933672317431671824172983929185769,35421784130494945863148,232516966640243189288105493089641290642985202942761992930096131761659295213046,290168910637725959495099896,15603867923662092464246616345275072135156327294015727025911603406290359067519732327935]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 151412019106648630222227173597971745165011380015004936320471579233595009209789710834596624280629077124793244007366935239920537743851611645074967176348440436263884181386215325695622016913038873832451144940299815269960244541471480699341587370546571692315694912447874884500142562963897471291725213456192173172002984341537789414913920496942528878223426015057402343422360804998692095710433908430061387627978904920799663156574950874240711352837104532004875914584200364527180914345575958427651982956733297060779268460148173594993893796164728123052342106169103183135665142903119417680511234593515137613560026764150726645708829201059998833272450238833149817328163049367819256973569240857869909369867253419992750833029005803319110710005162737209472809443089939160363690267618989256836223110306355609449417277324226062500523623863238738868050592448870018006893731550153384919778382721218292921833872712296478747233171574447358986324260663996689428787613180468118065209043224253608616491158819921094103430383495230872845761491986244172676170575292322161997920097689130133204068894797293755724015987852581016698877210979177741017030898803294361343414693791880442346766300482567740044975060093326436948164665592947150205177530450582624136337316271543890242558260594061338199813718981263578322379953170026231326300070409595135997460931631481993157328111363030209060644098230061971064929704448888302674439497557068406530779764795346343841524706939592197420036209837657997552518576369037025402918748659005939116048464187016775081581388031316768544986844508633492170112742900550887904118268090600550248224025689355547116976288361928523791118258699094176867751934725020193714921190946959110516254762276225923364905724423119008946463096795710742137514667612366999136606652877439794797821238414209272548001154997349946067070299406313351387751257024815442741028617225361884924347903256197238332833496618774448963089857207367356543829430521973330039420739492901336447150742049252212316617960327572870116551624919945715251179418040353933283742375896403810435634867099539325775423352933441154005152693380129414129369097879717868188377661709484678944054886304706558949106858994833685864037954548011008568606807225391920864101504846253289337010017580077209005296341461719389630267731100657019242364503036822195331002680655569924499293145764494478666946759095620409598143287949891393494574562532269774734443785443004801442021145354108741774224018276767514594057177102972931262831818322994570419483294808011640616438046281640786765735270712194809081150134334754125534046549359375602839208857011496670067701770927147219424757563577469647499110846458344689730432319789023613848524198063418018512577688327029539905743431485417945687487507063702021934526414716808785731158420565189727314955571076927677406436223851838515918274424430250862859359896102354967083277832929055417396341997952697574462511890343626669907603385014104100145290640710243571940947936955615794033307902616535230)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [275668147256834132020078166,80426164161791442316270599013317650008,28383324327363765751635670655270375545108307210129889815939250692576683609,1904776276840225562625084557079153040094400635924563422575642985024674644360078986,1904777181465909249185532089271017123769333326383328195227956817791247786596804326,167502525319324692124102191981284435689,14686098824923804072133376976299767,37634745028551598253817,1017791214406333026447228085247235521181757004785002270,257527913670269359289575199,308310915688428879440488293,28383324406349189829189399384878756183901073312752808828111575933866911624,422944491019293103487159231931557335856717980444056482756365821840,422944491019293103486713200692037078645341149934273199320865875857,28383418779326561314998329056938923155449602560261783455659759112953964434,304684285785520988619188120,3464761270430220761231068388611703058923733958121893667404519471753113,3464761270430049103766808695592260077705711394226329978529285848082330,304677644146914148392282011,275659882268902548737271708,28383324407994694263907967540907725677711262295431754531542831088337332125,3464769509201647242846483361423930045683993379103351739771950570842014,28383324327363966618891207413871957067356629541425443044929993716762847135,35421856179289668888481,290166990302589734903621540,19797741476888418943878138688874405,167502525002367304874716382547309668262,252572792570510914065176166085881145255,232516192889765614943715832061586280395912506944009611984225897681086848083880,3763492480381300654498920671145,51629113476070829378069513338123920810362900313503249195771825,43291217848340846123894550826481393330846124626516512066966185299908929458,43732929614535442206290375201667122959803320158907992193633997319723460532,44285069322278687309285155670649284995999408876681623118046999257627404213,42959934023694899062097682545092096109128795954024908899455794606657939382,43401645789889495144493506920277825740745340022866741252481370995676850103,1531978881332397784644719976813719517949715546304938683412096852704457180462273290600715298745,15603897566436495464943741438810922847698225109848387626749958137083749082966826854330,103905757905481235898424318134427352471502128015889094439761645371558811193835966597148517437633341380,304676167236186241732945861,304676167236186241733863366,210377886208024209373013959,15603897566436495464943741438810910869595333385209169740042556092057008375541321607116,33945288092232380032973,422937259798093938030339441039932007267384115857466053278919731157,256319135064132406046861271,33059411797997385590744,270826244899466171747706843,291380788044465580995553244,19554461489490527630727344280217566,15603823459500267019632175114202144448490473646855542849320320775460593858905717516255,232516192889765614541956771131881310478979927789647486524084069548096282863587,31879811257309774587876,308310325320554326405621733,28383324381666621346768664289091015041070129746512065329276681443334858726,422944491019293103486713200692037078645341149934363297701692352487,287759176754973586400716776,232516745784412750144718272616090957491373697068277367581537697484281834547177,2505867515848834523959157991402,2387036148129485328607315797995,30505942512520507894598563736070125,1238076662218841188254977271791,3464761270430049103764250666297179218624275520463703108930265980774386,31731660751601301825525,305895129976414305964140534,28383324327362962258057696834291794569858360729558672783959738658266720247,28383324361920566806042751577166015365157941010660209182239157228099512315,3464761278063789508592291944108258227767695810422603943819257538586622,1328607926341365689192202786809801603688447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 421948850625131372596940588266878822990370786283452387183329418792744323148844073912999150914332255590666571728401847229842322431597170107996891246013395124610288753503946187870303407110359866800994222173226978749065409687683890126522010007336827053608005942340702259297802331901295008856263277391769834069240328422507368272432600435167734144983094115171566117607037870393544600254887802213169806235049721008003071850701832820979296872908493494741144248995801990435997712644969152577935047681033224269234031832578064230333778904758406408976285183591217233334612106995987082157087181557438200952299964101489740575178886764229441926060204986611750201117594604563492600027591047188775662653979664421481953690582495524670955288525693956813703932353862158949320584351207569156415795805290107868875553318883991940049254940271660110967346626877619323095869346373537458351642572109731808437680858187442819746435190672458384066271163535913636348028869835766004538268158238362695934574379522804186076271716167708536720538929709120780911934463168528868770854175716431138458550333116961335556238649135763730071324693621364195160817730550865073796643000826338984957952581743595046553408030852472732219129764321481823328929534826252547985388769148919730702369523060959480051140380256774961192627239646973044436829928387544572544503889755386504052289287234372043733768165530084057406219724082198048403945832994680138101886654958025934385775512192896083914290087904975630231350330073105481379117391763630936639723604116151237921720340140177201589334636299344626738818521617340192375812735751005316186851254079868825107366408627050427532888539067497162039893349917527536104717682899182248368599590627774564921919612930353313871438163081131971615121652706356814336963565872630334497642088225990945125696477576774937587795027023877424768346441369912894426171736995942901011822193277358928837570720807036374515670487676196510867881832584989306403736646850272383173748655142862428374976311410527429267005270128829877932126704463426540174841807047676690647498112280521017832133032764745470364848183342477941674319468110126703644828484915435655907333883212146794831535246166264378061460575162882174001265224937858248288562282841025234912507359719535319221362477841341478386514828085171435560045521117631617160393818078572728779307499914650884335363539586343881302763896410021504505795504198959910931754208715356778820778425552991956938308728682935120936696760363871667243250641153114070218790642158596641492178495447869811016310259599443180207425510829206388858719356516612194666472700628066927849867833212176546238618409388994431821755599855508594474326784493850368525214301421445247862659482852669066444778969484175301213156489351685252120165719488920065461103573033932798701938061765079408536759743894985626892446338443005282136434374927705247966881400836725353690460268174700418874841171829257968635967714748060808880419759859288408471477812367704455881753507973322870151686412838299715021927448996785541422689107889186546806510637475195608800211023349414036566908395544471578229159601733128798851141698153739879414104781409831530677165171332506225715590655700108097055462445281642664640177828695457294082525497874305075921494729280650581496982253115288)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [270826244305052593585825885,2525689066096335495486969784415,19428593694909443601707431994101819680705173955844329643585620552030881432445060556916,220049292764972032854337754,422944491019293103486713200692037078645341149934273221311098431716,422944492367919111368584591396157995720682156922403779366542551328,160191284624064434127591094443447986468,3464761278867356622409023911780930914072600881083247537035873098836261,3464772800212110514262892338179164044219181908497570809146097800227118,308310325320554326405720367,3464761280875391611693622095624127764631839327030258718231175856302391,28383324408002930606055438325703099622971216075342583676712047842304108856,15603949491958028787036865068116816804645851062057422235689718123860297912604666276156,15416493386689754228425211498801470,2525681805752205270285135587648,28383324361920566658914198725943997898832800349189952319094928195609078081,422944492196279610791605022924473483931358232021570601405008226629,188998433733285360514510198037230779203872960626730584551800500531835504199240319090207054,459410703171459715525683538,26861594224124881774932,25680714168521618991446,3464761274648506672230736435468458601543657286840944939558549091952983,1904772657564535665467171212629307765784019133991936292290375151314937000974264665,264782796915679820830583156,851195969662858509757308306327364334668607163066271374842119951642574812987329124957981433887918352411007,28383324406349189706586754556040143446704982843485109455611793833712331181,3464761270430049103764250666297181213602084135642006008381902473308590,291385510302859846329772463,232516966640243189288105445194405490588338403284884800584128144352841787419097,6899419519108055973559716600369032832724095672504402529138199266661355321017798555295379518544139781590133247]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 148976048322783388186048326165770139968637910429685782482004206936294913111237419795635782057478934450392406953578732294395103772730199736505263284329487075053065654655452387434445248260110733070399568779538715653213576243308840672941390453680324733133263528935656955470155996545507621697244421573588834556742493633018009405201019187399121483037996089899144070990453752983439874865730928001674043894433401731600184140935874419093696797215928731355525420355851985604315149316626632633563707804580812617950217142720510251014441459292178724883208559990843098006817178461142067308273874765464839646844418811499963971086951113085687877535147269259311333575147889486517767960678929636485433974916031226581349613372867243009189919281147953555354791861333376240557247063012542973301549856272430231739843239720353282137893259133018171462212100456824124120398193116731749244174295738074492751680120760759717574923558883341990275911267025717931393763751354014930620702319675106542343903553295299557317908213574980737895732045309826591293094340896731440822175535279414544178236398587423146466640897339562503413758349478271495908302309137145623501393622299521965944847744704653371325112211341043616225856184996854229666606384572702321425673892407563304687127383330732214901976449956813074598980373614037931910673074623703159949196602214597495353816992497031270847483873209726067208187988540256922022751104838498274145763019562998492694388071909485845865785013456544306231053862289704489459428904527475782227158179576519720146181894496569584631346863742743785993692815012923761961123037791622187906292677661543060037937271016550792148047759728973360512591305518022387299071538671328089970823752485384796188808788464781674944806986672321078417806963763621177361068239005754709421664960876792993792835104386882535293194128219356824467678144827905133875541167055258248746344410781036851890905332543363782477422676406659528941298210835108434864905463530334154206127454216984877956050086546020574451845694414817074760768384529215873392485309885954409819393470630706786911352240323095581993806976959219452119691643705723940199322606359567888631617893136628297009351272955737885341858598124493336627755565272818668527367089290538439848928596898533765338358480821830368998889940162135074107256828272396471972091078636581911861538771532039067419121503592444642230653861169001808805438506664365762215765251866607647890443274681035619870617930953872966960007022249895595191945981534378216555032649587250808150765923457363441376709982059039999238285648374691965261141299537295212269904028496272410409097653902487577861354424424729058029221928295321819393571493069579193675434869650876970375641066705867016497723754135006632862532912189782558989527782493155987882918021855417536126645469070361104261080019095231063449703905196132551411826115633325004208729755817732693702494909774550999175054870657883750857034471851921188475996548207625149482796992830660017088387554039737284889254832178010273447456591351666380935108561610424016975005160195096709)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28383418779336002198607993894078840851409869062633155896543282723958991506,3464772801216471287904518489754178076477996317208633936985377251175059,3464772800211571051883610920440575897058778376852685369874168163510940,422944491019305076474482857570204080200639541507873558725802240863,422944491019293103486847005163230128415459201910175755223966853985,3723869935610359491758892264290,308313424445622903939509091,3464761270430049103762058279889695068152401886290668556547028656499590,232516193590732456415020839348433923785907847191281650554539718983074855168907,51628966188878552671717920006352182451823870841586082827381644,20528066689833652420308614611872653,422944491019293103486579379869347298555557695580502980031457176462,3464761277661515505216342934484343641853823890693630479529248006515599,3464761276858046483086847796713362595683202975351271850469054816889744,3464761270430147186478963569215111825003639124032500193081772135590801,3464761274447639416698362383400419457171340229324195963288475248012178,422944491019293103487114614105610629861888792863180861029196147603,51628966188878552671701584456707433905707726565339461254556564,422944491509721608483686814379934015767985867837426265049862679446,51628966188878552671799587774413207683055080747369707198131095,1904772652153000364121943412326547404178576477525442611946419834789807379941600152,422944491019293103486579379869347298555557695580322836046362356633,422944491019293103486579379869347623628710910491773052525388671898,422945295861461169517576567775388073987842248817470171713740123035,422944491019293103487382223047992997339587221482506719749852801948,3464761277862382775714859975658478936658914209627896213149791380482980,3464772800210761879272256964854916807422710269769187758420977572031425,28383324412931208058474223552918797187470082978085588932980589895296658372,28383324412931208058474223552918797187470326723527564067215196433259867079,1307904923935759948770045793895345898084452237616561843124530628549326305286583964634415279060,422944491019293103486579379869347298555557695580502980032262482905,159159039548745203625800260968047472564532470849956657998872280584724253937904519360719871]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 197447987599195515404687415957271042321008125950139703968595788754013629690579324480877518410766362980724251306393211681630769188441328027439431287594548386366470347740749659174973860597616824234559398250209919630534405314344410988959718476783854406157260307209246194290448893665647847301771845291782722527086249249541403480595162770611793965126452814396417912642896537640355871789133644729754352152041581177138252744682057745628803540352622915336702543288440556161268445464462320742596657372492249639583493281903940691614553122847629492562890928266936547445249759709968601442208378810043933229252143783124944090640736212659593615168830799737338885484996274462447911011969753839717722710085537585014188070536960680585674639176607061405264174400404352296057544669487315093514421310928368768173694937987273340117613406048267389568115583139453781862299549081475389825206897667654987771343732495432160197098634754680469269827971604376447322706541414056852837391620230311365938271923549705099035597219899247376913281250452392801822755035340002519712540732435270226450189048868889827514706315219326001656269404948034750627021501271797480000697068149003453120282894687158724740843995003516405203627531169018081340550698434320643323587615499960822198205108855467085308424621113204183704258560352368285640654824097110539890560643256287027285798519085136695279085012653778590166767099940706618269812364348208506009654590386249428483036264558851374459391710509256357803090579431293619622045078666360759811053258894623946663754363677456390296441832210954764351152587963884145273130299901159376425067820200464208778674936654199285740502837645529321274266126906553306889379930713598771132932334885569423911442574889198544139695960396688310256331840162202302482809788600720812679983916681443185531691744110701628376736096539019986645394525811983703205976332130596481944592982136956274011293192476996545847315455679294767413532212369393209841094773224982225722796171452377812423452770806021261997376036781484758214581759366387140942922037104809482945677058611730492535635191609756233845683275519310522698931949075326652008359804794961531414996007649947416923318865370564228674698217465226299756420121230421857497924094755687022358101555985087326109484802600677945809605984796030611906411287659465166752984297780251711898490685954237792407560183787353456106300336212142776435038637867280886655715943137092185848343781178374400614982663369108211867238225989501565753125146256135295525724098070130871011239413677607401694713679357892115153184240287303846841045985594067658053552521378503687717173096164147156225537155716130143819738521043118899130510957795775077649518990321968504047512700528390496612166793361149122353717104773706771594017262675474966204535777385408043824822694735615900710305292654265480940860452572174519432985759485888493837021582346637951372867620826189807931428260378139246080826271153044746984424857854171755447601128167746365554549146998274287317764070367373307136182270784335401179955760)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302364036728338949182322321375419177942837708894174620768]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 97 s14 11264 (Replay.Compact.unpack 97 11264 12380577071393027428352222370825341775204777441874915812794401444799653146280445447949856805448930975900282818517109477204552908445265041521409104239702957122648371316340940617608967848643375850747167317645576110556950304948463133294587638264433533020105053648351555722730519545810444047677389246621354286048745025776564985204465368432837357138140604340378162595835014680345537505812981705243335213598835666162539040112445208974759687664539938654209793421681163273815631395232614565843033441322665638639566809909973484735900189456579235458916)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232036491323215657241801590886300640777540302873409855840856570917230726873088 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11360
  rw [show get s15 11360 = 232036491323215657241801590886300640777540302873409855840856570917230726873088 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (232036491323215657241801590886300640777540302873409855840856570917230726873088 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=63 ∨ i=65 ∨ i=121 ∨ i=126 ∨ i=153 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=248 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232036491323215657241801590886300640777540302873409855840856570917230726873088 : Nat) < 2^k := lt_of_lt_of_le (show (232036491323215657241801590886300640777540302873409855840856570917230726873088 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232036491323215657241801590886300640777540302873409855840856570917230726873088 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=63 ∨ i.val=65 ∨ i.val=121 ∨ i.val=126 ∨ i.val=153 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=248 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
