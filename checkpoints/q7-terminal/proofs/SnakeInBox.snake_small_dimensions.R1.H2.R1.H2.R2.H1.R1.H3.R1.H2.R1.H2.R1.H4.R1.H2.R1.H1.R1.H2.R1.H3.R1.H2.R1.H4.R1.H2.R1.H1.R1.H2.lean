import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (leaf 108311358775427))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 13745036271621)) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 84122371432581))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 42333143932933) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417992845)) (.fork (leaf 114910844559497) (leaf 6493974569610265067656)))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844950634499) (leaf 85222151577731))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46730922074117))) (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118207768879251) (leaf 118208171548823))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118208171532435) (.fork (leaf 6715326495144419672198) (leaf 7896026202252887867526))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462601)) (.fork (leaf 101715094446217) (leaf 7969714099905612644488))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 32437539397651)))) (.fork (.fork (.fork (leaf 50029725442067) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882882575)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615247)) (.fork (leaf 122606352326811) (leaf 122606352326799)))) (.fork (.fork (.fork (leaf 122608365609119) (leaf 122606218076311)) (.fork (leaf 122608365592731) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749213) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 53330676293663) (leaf 18143888220177)))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 8265006124671624773776))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 23642117529603)))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528088969221)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 30239321546787) (leaf 56627600613411)) (.fork (leaf 30239724216359) (leaf 56628540153895))))) (.fork (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628540137507)) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 127005338443943) (leaf 127005338427555)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494)))) (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 8560118009301034123428)) (.fork (leaf 8560118009301034107016) (leaf 1400875))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 58827831861283))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267)))) (.fork (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 6862972516324592599178)) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 130303739125925) (leaf 103915728511141))) (.fork (.fork (leaf 97318390243469) (leaf 130304007577765)) (.fork (leaf 130304812916909) (leaf 130304007577741)))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (leaf 61026184060971))) (.fork (.fork (leaf 61026184060967) (leaf 25841409253391)) (.fork (leaf 61026049810471) (leaf 61026049810447)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 105015240155303) (leaf 131403384971407)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 26941189333009) (leaf 62126769446959)))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62125695639569) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833297))) (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467)))) (.fork (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213598883) (leaf 103916265447589))))) (.fork (.fork (.fork (.fork (leaf 103916265447573) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 1531963))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 103916399583387) (leaf 105015911211163)))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 68723570860061) (leaf 68723839311901))) (.fork (.fork (leaf 103916399665325) (leaf 139100906021045)) (.fork (leaf 139100905971885) (leaf 9298023808194401632412)))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 69823216705567)))) (.fork (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223))))) (.fork (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 4899528711)))) (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 48933703852103) (leaf 44535120453641)))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 59929625469003) (leaf 130306155323595)) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8855378520966094717072)) (.fork (leaf 1728595) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 133605361344659))))) (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 117112149942421) (leaf 121510599237829)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 52232641372183))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 48933972287513) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 138003407790235))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103053766869) (leaf 123709890928845))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195679)) (.fork (leaf 123710025162911) (leaf 140202833862815))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332555800657) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 141302345490641) (leaf 8302034753247350751392))) (.fork (.fork (leaf 63228831637603) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606166782115)) (.fork (leaf 8634112179769926238370) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 128108474425509) (leaf 128108474179749)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 61029808136231))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 57731273498665)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227497)) (.fork (leaf 57731139051561) (leaf 62129453998121))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (leaf 61030211084363)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68727060930661))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930637) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368015970476)) (.fork (leaf 1957999) (leaf 69826572574827))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 131407411994799)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 1974385) (leaf 62129856946281))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129722695761) (leaf 62129722695729))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 141303419314385)) (.fork (leaf 141303419314353) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 16577896691)))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (leaf 134706483732693))))) (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 141303956299993))) (.fork (.fork (leaf 141303956283625) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 141303956054201))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 141304358985919) (leaf 141304358953151)) (.fork (leaf 9408965512754617893054) (leaf 141304359002361))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (leaf 9482770506746634698944)))) (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3178765) (leaf 3326221)) (.fork (leaf 3293455) (leaf 3326223)))) (.fork (.fork (.fork (leaf 3457297) (leaf 3227927)) (.fork (leaf 3326231) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3326235)) (.fork (leaf 3391773) (leaf 3490077))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3309867) (leaf 3326251))) (.fork (.fork (leaf 3359023) (leaf 3440943)) (.fork (leaf 3457327) (leaf 3359031))))) (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3178821))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227973) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3211601))) (.fork (.fork (leaf 3391829) (leaf 3227993)) (.fork (leaf 3277145) (leaf 3211615))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3424615) (leaf 3539303))) (.fork (.fork (leaf 3178861) (leaf 3309933)) (.fork (leaf 3211631) (leaf 3285391))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11678048302) (leaf 12214255623))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12214919222) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303)))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 17046683655))))) (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067)))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 12482723851)) (.fork (leaf 12483387450) (leaf 1695755))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875)))) (.fork (.fork (.fork (leaf 16107266160) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 102264245534736))))) (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (.fork (leaf 102264782405656) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 139648178307096) (leaf 94568603549726))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 139648580960286)) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 139649520484396))) (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (.fork (leaf 139650191573046) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))))) (.fork (.fork (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (leaf 16107823216))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 131955623329876) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 139653278580836) (leaf 139654083887216))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩,⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩,⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.upC 20 0 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 50 2 (by decide)),(m.bitC 50 5 (by decide))⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,9395408898,5100507139,9395474436,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46181904453648,81366276542481,151735020720146,46182978195475,81367350284308,151736094461973,81369497767958,327691245096983,362875617185816,327692318838809,433245435105306,362878838411291,433247582588956,433251877556253,59379802542112,340888606314529,464033908625443,340889143185444,464034445496357,464035519238182,94567933251623,94568470122536,367281180872745,376077273894954,393669996810284,393671070552109,499224186818606,27651248175,19596021808,23354118193,27649085490,55572729908,57720213557,62015180854,57720410167,62015377464,62015639609,57718050874,62013018171,195732667797565,195734815412286,178140479787071,512426380529728,459649820430401,512430675628098,512426378563651,398961164933269543421546565,55572860998,58794086471,63089053768,55033827401,58794152010,63089119307,63089512524,63086891085,34536232497912903700559,204530908565584,239715280654417,239718501879890,521224621297747,486039175204948,521223547293781,450852653797462,521227842523223,486039173369944,521223545458777,21745864795,25503961181,29798928479,21206896737,56109797475,59867893861,64162861159,55570829417,32174977212080062009450,208931102888043,195736424386668,208930563919981,543216462696558,208932176760943,204533591281776,208931637792881,490441517404274,486042933760115,486042931925108,490440978436213,481642737930358,552013629591671,34536448719079703908472,244119770468473,244119231500410,512434434576507,525629111111804,512434432610429,525628572143742,244120844341375,239722258862208,244120305373313,525629646016642,516831405510787,31947657348,33021399173,31410196614,31408623751,33021464712,31945494665,33020285067,33019236492,26576785549,66311590030,67385331855,65774129296,65773605009,65772556434,67385397395,66311000212,66310475925,66309427350,67384742039,67384217752,67383169177,60941766810,60940718235,56645750940,302267762492004626020765853,274909317206174,274909316681887,257312835670176,547622564827297,547622564303010,547622563254435,556418656276644,538822176313509,538822175264934,538817880297639,279307900653736,279307900129449,279307899080874,261711418069163,261707123101868,560817778692269,547623101763758,547623101239471,279309511921840,274910928015537,274910927491250,274910926442675,279308974526644,279308972953781,270504289996982,556420267086007,560818315169976,560818314645689,560818313597114,552017925607611,552013630640316,379611858025047785011482814,25962752060549764298613802255945920,35421892403824187412675,2525699939344351588941450088645,218841106616742743149580488,25962752079892577304352679485509834,27451673835331179581645,295005647204103767823323344,251482546378130106297258199,25962752021863695240977312612389080,311907879299243541086212314,23909610725211147210971,2416152797,4026765535,6174249184,10469216481,36780085475,38390698213,40538181863,44833149161,3490025707,4026896621,7248122095,11543089393,37853958387,38390829301,41612054775,45907022073,129757137703162,120959970414843,120959969890556,129756063437053,129756062912766,411265941475583,398071264547072,398071264022785,411265404080386,391706724319651455163306243,31289353326164871090436,33650536567599693697285,33650680682787769553158,394124871286943072905269511,33945864629959086248200,472847183614217,481643276636426,468448598135051,472846644646156,481642737668365,226526510551310,222127925072143,508035851194640,516831944216849,503637265715474,508035312226579,25962752060549764190503219527389461,2525699939344351588937154498838,25962752060549764262585005237047576,229719520423821942130184473,2476167837747515523381427867930,110874169627,86178107676,220047817025446136090661149,379619974628471217820340511,257527913381994995692802337,276870726549865660946780451,3109892780192054758674024436004,111947911462,110876397864,20203726429766389912307142815322414,28558900489821163078034899138744623,461828554846805744978694449,473913975381508598435877170,2476177510334555939557612818739,494455678061052546466844981,2367220645020199975997378335030,2060145022143449308805405741367,2476152119350389026202514690360,2476152119350389026210031046969,2476177510334592010144664064314,116241895739,116243075388,1383073708244919693518825412262765475238207,301056917940763964056211777,291385511383846930658562371,36750364204313750999365,461828554846805749273661767,278084965896596592349352267,33650536567599694778702,126291426936989628764777006963582243153,252563705030938630862968033646086754643,102284235092,110874038613,1709784646780773366659653855012440492937559,102284431704,3773395991840173693419877044569,696981374102783336584288512231770890441050,113021522267,83493359964,110337495389,696979375635865440794415236090395668844895,1862087914042038434918423728481,478750269027835068952154466,102285480292,2198811231504886504404969623910,27747218134252147839336,470287788290532664729211242,470277161668759962972721516,67797605706495997883648211980384342384,3070244840157428127491185906033,85080896402656397139494066357909393781,111948763510,28883300220580992939598538756723063,301056475002715806500065657,25475914766627096899847914416869754,102286004604,37192671763905632932222,111950074241,3783299521305122734857978089858,3525801946881099906468214346115,114095001988,102820712838,2228539926482603772240298643847,99062419849,284125610047548079492993419,1881880445346907620353327534476,114094805389,696981374102783336584288512231770889916815,696981373615767788967665741560503438676368,302266581756288516842918289,555392668548685884668290331002590109766035,25151356598886822673028004585443732,3109780340941191454815375233429,2357267558304590876233798455702,25962752079892577412450068074893719,36749643318274314441120,86177976737,3080073407070967122474071757218,2050233034920795848607724900772,301058836456188620449812902,70456386216624323759461067773664432554,111946928555,86177124780,115170382253,461828554846790351815905711,24177890131257704209623073411109298,30992789678531565876414272769593779,30830530399284500837729454481379764,479948568225676996370370998,4288379048182891887777912721847,70452816175774495827795735522111001018,479958604479581744309408188,70457359891139638563532955323616924095,110873776576,86177714625,5709671416650001142816093063617878126127649218,18287738184345493657373514145228260084519866827,115168022988,308312981975986514648043981,3080120554292272171703679979982,22716853402797709424417319644860883,250275686990227881483047384,25151445798269497118827035401425370,2416735828444972180940004954587,114097164764,115168154077,2545513032866859723422497837535,2416709232076940659091446305252,195868859424670205243167205,268409573888093159636570598,276870283918123871910334951,30830530399284500837703066202313192,25151356598886822673028008880935401,25151356598887265412911171535933930,116242878955,2179035628556287330485604749815,28558900523671824005096054492926456,22717170333583424735482398665904633,3763492480676610742045980365306,22068380834827200363113491885986299,3783299521305122734856098255357,30992789678531565876414270890545663]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1562906678587915529047425479253613063577387542501516157897514779155387701496482310486944798568633079567750284763405364187240653818898053633253908831090786933275839373179885830029313060152275630848663070370966447166569920982514520268055794413621318600389233631025685378063069530447090052958682403662985120194022188879827270866734424147740700525800988797203553301120228164609202022514625300464314709445527592068239839737922875985996757889064111282690882337833819503260687565773781951954502276633707336942492133953305739995227469421457019207430012594581157376198982466103735764029649949587481991537949103898077943156524190139564254629955515013949411607857545746286389282453086264911071052485950623100995611002914324020088021015082645684067137460445349479190264442681744408464446660052340287710449020593589933070732350373816881901797121807970214792230980232118411017544372253766786651581762411466114756601487124854709549470649036282611437046217158915192007532451353976113302975250050986968438977945470914263979069755651782691787506641189001822061977392579863927158113058817018538574052877627073192248932306722638639795924299889510881360314153234143245649813729009061490031005835452661174261767727691554826011621671585882770907627676573921174324902640260521059331769508912254287448644548033952250946155594781197630933320510332806098619625223402421229171140910108936587942380752768286052279284523130963758150949624539910470348978728473902178394839904277566467095423257089244014532612155889035152779783242861211264145356757992424602317675736064146331094628018499689500695641445765850379460866130912126541401850977833629249349632538031259625783974984379295266501029730585268010000019115412924292159991365025591048469647576665744008930888780804807194413655785754958695403678134581319511573030786029965799698669786490497700078811713186750654396775234524971783452790178403773431380651250719855631133872105431626828133387316829895606379969888984606509422541877518793986717937997888336031009328062693446375139417992728817669694764186641241560286858160751890596365065424049985794189554820428730510583812359133523466466519361266897118337643289025908362741035296356199221762331134867493536996175878294560788006607324341796112328001037267691798788509749646852729858911462934568437146544188615286617254896501931088514971869014759459076604401718102109883315760326677680979946776414290809650414056130020129148755698171571775448236844954757655661747732373523985139997602495673164306045178833335705671897622467348692967424107690880701823197010331969225575759638012415544490617501414512784033450093073470349742008205649334362874991032572738325759761082111521323354858109777552447277177217804718626900718893148400519797912450766841796741633232999591027385227855857600204552336550985859892007440994822832782397675509764778129013574253019032300208817096256847804975990419511781030276398291407280678286924158300226951486678066643669527674898519216687367169038802980701212647014962400230255417989655291701688638268807037747962020032938851399676386951005095759231795097660331186995784437676201969920119362189140670100696382098464046326406733438754985320986294638961588795484222845612742944539380757447592134971339140789474514970078926831621827255531757863578817012966552935266355232262597227659908931653922232584540961970851161375132621245063505710957755967429847534697875350516931511317464818296863522375408587579282394391439654189493033246401495185497042375329964999322704018438017747928525652179341484394498700222874277123417103365080222983373699957998865194044647448188083089421527931614511877267331200769314449627087604857078656962701243422957145258421424984917018425781938312935758101281484425264801325072008892732042814787379098590250557053419864660589731079436868802846436080442299965157053891954247350900324802775310936642197656037480732068495389740044290212189355300659041089658140055125389164164655384831773513887348097386249179297811373121533614778012917009250940325259479735804474013179762830901240476179312728182104669989814667431533353965209552020224222451599019339253066664905920387182134759277950230936474508759085933832532929388330927558288237635571012050608994890865690552371513998495212762907950540779703316063112208604550786465695965982840541996374827204610)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3783299521305122776637540635136,3783299521305122741453168022017,102283252226,3773352469772257303688145932803,25475914764209097614608468057952774,85080734083956028483959120700346536461,3367345621852282965716307153422,25962752021863695313052498836361743,253892933046530587658666959617190629920,102821302817,36749283285420354081327,30994037618806116624674835280663088,3783299521305122770042350047797,301058541308290038167605815,3763492480381408725488492253752,2232389915081237018722352800931184092353087,25962752021863695313034906650448448,3763492480381300654490599133761,3763492480381300654491941311042,113021063747,86177518148,3763492480381408776077034000977,374776154674522877107835506,3070166259093691429063660081779,3109852885197285618142229107339,127895220370994013727906730510039206600894300590928,257527470516024240295744398,51629064439212158100040091037520016240693000707207895354086287,422944692254377500145872751402246446635779167551133224238352077715,37931064005982097970094,28383337832020872890306859075994007667940933043068558576275618435311768537,114094019546,113020539867,110873252828,25962752060549764298607203038303197,2505867511273465499942878843871,251477971261320859529286624,127827189906154486763810284665411992800273614517475695144327719558239550250540774634460159]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 134266129703681400147044620655583153591035898887613101338637631582768694076595662819296531156942091153399550235457111365598170007618709768019446201266926629627576191623663725753152704936700679889926459848756799953240709167584748795865588606121527776648031999697778542713645350771414852844371044074223114565235966507071857359407589339790047528762319099401257834663239554088538411524893834423903058832340113257065977494955492692546098569770283189376712033115073698075479071872062478165947658072339744926401526628847209263537640967662575345866702723348673544088200349437945739296256113231484598745930350292905907303625419965496291793951720766005913473132395258279710416097160164174663517263884179339512944623019891532576032995052755707804515935851304025348799333695231979458619367023728497599920854122278086485289769748983042544363510612540608019894581560229868553103385916608122838446715427685384217434773083896289318696346516051639144337737427521657690560698690841841428398054488826282559502415397173271829386811870712659614752838077697853161210261236050723833386987801029866645800393290005050369033102675509943051137739137579186221140660189641389244825336822592038065079320230110270983692362426604092486811787857709994986742241013948372443918011790992486775728607521727849372811316293368540291636032859048735073960050942685775397639317008048409716107193944356599001935188340099748104974900001002278407351184720205779391757890261318721357745852264911645248484260964844159543191158773667498778854117223317779629039762994745389018406910052620378045997007437606408024342397524272818083550107903548558521214304517057463103064491171384591571384277294855085961346986143226708355737232398719135794592136562236032530696367523331093857066055572032777961037873965477968825379736354933765038524425214365908056056733947363837406892610435764531878846365415589478816203705737201148089744380218443664140107704317563641301562569971176302656802144589100372016024100275858115213804503120330471364534892986989976516310052477298486311157449515603717309924511493565142880444177351864109321272020050730670147626433741365593020898835073948792193939609154950363165393738621875301995118206070827498119393979694367367898811328205993533994250266549973384157358106179273311938847505538000916080170964310394416213774002377243140194528220638512723377567317011564882138330093017031380200734509323101988084177374140915670712273670948928820076715938794311376479313889690950989562250615863971239280996673229972605512137419416971730215388039979875144910814596341059078875263197933110865623340799241133316260939684042013713527649919279936872645234009581331846812885949167429450225482607120617327200640149283489120196035613432199552489586275719701431611039578535054210100402071028029501071613211285615796791619856802018702924395840421656990278064997198267801431128557918754538267152868283170995108243342673104811175282287882100875110120294866404292486516258910875354240425673384)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3793203032468739777818263032952,302259497341767517918795029,23041411592298500866392150830880102,109799773543,461828554846790343225611624,2416716485041508486718147040617,37339633152170875229547,3070233959825105641224507954540,696967412583903376551116235834102146798958,24015403004543193405155310282773871,25151356598887265412911167240443248,6302367035364769363227488822339659401919031065450208204237,3793181271361012626553895589326,388074338762350189234427343,3080149569840360739476367480272,388084079850297972158830033,3070273863969513885511768937938,34831632655246777521620,111949288917,276877368242553078756578777,3070233959382329738058779629018,3624823851101936661010415195611,297428516934256594264888797,696981374102783355927101626065837685216735,374784271350003903954097633,3466348180898822679940456748515,3783299521305122770042350179812,361484464525216039005656551,70456386216624325530816945786311742952,9317956058027188911068416241286539404453251273538647954924,32470161148251430589934,379620269776376397172643312,275660471844029208750069233,26043881735241000870702729293338104,696981374102783361978372380764608531011066,277154422952952319776017004191995270653,23909826915584906827263]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4797412352900043346038916024083559294566249277966229625260326949449169581230979832610809752298952456199025055618573050519323137640947797065311643249084876828522524808891357097950298830261212505480482392520726892057196110132952600143475856750257830049845082888544224492339667354215528074774134883901176637966759750280268656293107706210950952036664309993197224425092214945489169447284553310713165783828833982331735739925811904053775823628234207696711437171892837552336349876749808044123888203830737087956644025751093380612497306595117037769716714617294010287239996873895001676041094300425746835269289918845460315992078836012788169683066182775874095961888977429333759068385547141109539062461976105100239406998623354460468558723987013697013480052031324257163865095407102715836892228993588178884899436081617640663157834125189030786019848265364397467047384024404751645479289953195185316210188692335167365330425909452415644062918286598091575648659250016822206524886885732368498815082435291627008203837201383411279536274030440705795401560585759733636590894614956897918262835173792511348230421272496330209443319577697468273463588974601217927855352621033881782107531372685316782760527718903717773237152883412164806103572994548204289724080861049880746159562986236836075924424981633038740950910867937361067811043004487295262749379707296345661740491609859872401262300370201659770029381735375191161957515667629794393120577485798650769864193225252716618527376838395724231659718540395378974633586139725760919686836620017810692424991769948477056287180533658344274133781002433564528478188249338852788803584776307689530514423489965468698240789859839548243881092074782025061444233608734055165589387628049171013281359903671476964448197698424677934225268768506498152349428901310639363982598552754376197345029422107560817455605590775715593953509819603450558155621488913618427925597139195053727711143830394763012120773618731460363940581050857245312198111073849187811142052806200665514255661219381039688832670973592015317517239415509322490817851849949270127517297755756530203957287469836427327355069083417458428236554726601883640686995022972244238968142285821792089532936250615683760017990539687936536029144770101232461974634098173960574917197120008954254588438742345167101098205190286970984466260900510133489499243622832752876530141802749948218454865489293176341943349507527754218845595955529983654912593474317672864002047071736976799512046903758055569358964285712512433738614758372896410513654653368323750050015898337148097890906117073691618365392536525292710917777403094039406756790496153310179277229610473868973116541412946561622597838676198658588179575923214745244914147116503079478411591795111342143710958008516545190966762565199070121373820351734981002638811136983855320600242400765433536639713524909746299227669760111906646329802302759380517867604236858821068881195762185530239970785093892218392951704476933897410142461296965256183141218723490909653245)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37487134778853996598785,127895220419994674564521869248765150071068923041282,33649779844097590302212,35420667275173707650566,26861378024972473800200,23909718829193849738762,37487062721259958670860,220050178208687569570338317,33059484033738884519439,23909772878986988361237,32321614270791040505367,696981373615698460698393135481845781009945,3773395996563116707419159270941,37486702611429177890335,459410703171527897864082977,25962752021863695313052498836493860,22717170333583424789525594193958437,85080896402675740690495679971961869863,270826834600862953365214762,374785156793719442012575276,3783299521305122770040470345261,3464762923568420365635399036882195977417763832862120597500772777629230,468280382616925646485327670351186534471216,28383405301005160932001862877599481110356915918519074044303980035614610994,28383405301008375200457143690181746808454463623180289741206000560849720883,28383337886325938564746015004311620391896579158120529741139769800463914548,422944693235198592638993878251877359020822986918652902606094898742,3464762923568346829798334099077440783576757475157274343594867297261111,28383337886328951696190619425211680023104048704362824255239926882952451640,28383337887976264549240118538594310452539688766174000863172963923580065338,3464762924171316437229438211283331042227261048948435703227636547229243,28383337869872500150233622561100605686009759587298933694633657704867862076,3464762923568420428495315254040601278488965676236407158392280134358590,3763492480381408751883483223616,30108185147923100735042,32173968282603196323395,32174472685761461818948,27451601799733551109701,34535655966782998517318,33945288098829449795143,27451890065298370401864,34535655962384952006217,31584104809011551475274,29517817253581004346955,30107896891158669956684,26861305980577678693965,33945288085635041662542,31436639013189729228367,360275537912893099765470800,340930363831959589640279633,442485446296811935570007634,336094069753274360757032532,355439244482743809409619541,423142632912737698656753238,423142632894712303955416663,423138205676134613663028824,28383337897848488031760513763148438290760037789709923836200651427798750810,308303831273901293110203995,406213243949297436000261725,324003336069786156507731550,30830530401702795198816481860032095,67796956609947007405797159546214553184,493256788495342665231177313,493257378863210619048629858,4278463445251997265129083442787,113023030884,4169524721794883800937960511078,105504937575,475123491568991181428037225,106578024042,106578548331,106579531372,106580186733,484794307758040261008234095,484794898125908214825686641,108725245554,108727866995,489619974782594029768021621,489630601404366731524511351,109799380600,109799249529,109798921850,109798987387,109799904892,3464762924371913943615066066750113471585384952524658252423051965535869,3464762924371913943615066066750113470936347845207804798856739924383358,3464762924371913943615066066750113469800532907403311255115693852366463,3464762924371913943615066066750118123964499838144820097443551951885952,3464762924371913943615066066750113469394854932232457438879711272212097,3464762924371913943615066066750113470449570014720164708682005893518978,3464762924371913943615066066750113470611829291549378072073583903807107,3464762924371913943615066066750123440876482977808311712671793073264260,3464762924371913943615066066750113469394854932232457619030296658613893,28383337876454719026094621218816940448927828999005289168288983048615007878,28383337876454719026094621218817027561213760759251935792224520978318661255,28383337876454719222289971967688578630479405893566378711041466283380872840,28383405301007169481915639171227248244502344502756285353250130303287989897,28383337876454719026094622680363304494138835354327748138336918879750493835,28383337876455924572942738133520565504449976371962459100521134657729631884,3464762924371913943615066066750124105490480870266248164575323213436558,28383337876454719026094621218816929557233631537404626594493931111202952847,30255578934535570724496,34682797512225863112337,4863953572553266836,4863988756925355671,422944691886548635860453041940921413336601498702929900413238810266,32470161148247404025500,423138205676125801732085405,1267804147680352996499180033695,37487135036140255418020,272040779628483008852367013,28383337807336295833392558848439340406448898983927075331492220378603755177,3464762923568346829798334099077448096115586337315922311841056952325805,295012731618624756815861422,2416697142818690463010056738479,28383337840248395676912884170710149068180255997024683888094054786995754674,2060145022143449308805405611699,2436534410725430145565474789044,2525695107773648276458404779701,4576066273292424887,2476144861072528324441068771001,28383337876451906590263058362817818209101258283940204934937937201377220282,20447046011897116604632826269275836,5709671416650001251793502589716905819424724669,220051213280179667255105214,30831778316589461103425851427264193,15603905015126915497211190862151205256484794877176073993696376799653439984518042228418,270825064199759061132023492,1904773562521638048817137458696455525887694964578107712830926108623482374992074440,28383337887977068018274220655145096190292838618924263642028921976456648394,3070293205454462146271476520651,3070244848421623515705372251856,2416735833905766943472515978963,94230648532,2476164203885642158507327035093,2525624985795799388758018594520,1904773561416859801905662947066882638788506554104344027159060542534677989843441372,2129510768264001333967905724125,3464762915934606424973946842984964969249992271832552421412069614458590,2476109802223759500195002423007,2337456890013122228009368131297,264782796933714012697237219,2812787166336308824630218069732,308303831273901288814614245,696981373615767788967370575634328238167782,696981374102476294813105850433238800832233,85080896432356078487782381040131938028,270826835087190140470204142,290175256011325970941253360,696982703330749378297483459456909171988209,696981374102783355927101626065837685741298,127827189824643189204178182585491288312063655198120191019703689601976722032167538020751095,85080733776914257301261293372849297146,34388838702500582397691,3763492480676610673863373526781,25151356591633120091309052928169727,24015403004543045831202720606361344,2416730997464582686614689027841,3109856503120181183861853427458,29856974723800044570495395517994755,3464762924974908079954290092938804993231762543471600384647825697183493,32616654085183168976646,3109858921414632362678089488135,4040787420632753455921579235081,37045314008291889780491,15603905024176043878482300650584481611961495008714896440860327349678230423632685733645,2297893588806168727225953851150,307094757591989314265683728,1904773559650012737127278617456644547569247348937091259636494544824947433007912721,232516303317707163190977343150673187818553610719081452480528620650487444576020,36455018197933184128790,256315592694814884812986135,15603905016939259386223950607632633713305143084497584412946334789597871927279469106969,27451889966313866499867,34831632655242214119197,25962752096817538851017280992876319,28383337850123833673123761688338398410438873062488361362160410661569337120,35126023839124121130787,297428959638095568348845862,20447154954256206821151155791468329,2218613433034261641730739705642,28383337887977067748477179769765322826836387901965918800517773803654125361,2812770241374834219821772183346,3109856503562993133419739551539,3783299521305176813237878626100,28042438110221288937270,3549179592655148856,227305653569584767202826042,2476166622032429292946103637820,25962752021863400093072132722431805,232516303924375081624765219409233399998531990924117379701155782209525164971839,25680714168521618855745,28383337881393442581148096610869904134514644719489273976713161232742258498,232516303614287970097576688698748365278471105394376200598748108219107259619139,15603905016939259386223950608147582146955747956037994151235341939890924949755246057284,295009779833293012843763525,67797605706495997293460516603259197255,3783299521305176784648696469320,4090308651047897084812523444041,232516303924383311357729172399488133001854788086444645178489657025888458282826,2416720116099134423836301367115,30992789678531565876414268742539084,290175255524937218701301581,123626479682905264308842688850356737871,290175846667452898950387536,297427631472515661773641553,301058541308287839143499603,307090477604956506113709910,34093618750726335108952,3892234614885201898028365322074,4143813095423579995,25962752060549764298607203038566236,273244834714925284021344093,2080011867345974132072969990744461946951519,3773395991840137655824617052000,85080734004727866412416634278225385313,37634727000958949562211,270824768565526694137337700,270822702530190434909460325,232516304059174813956182128747711649649658804553906493244992217547211898001259,25962752079892577412441267955046252,3464762925778352561203043903712228068778161271258390296314249133070190,261155133526676654541412208,20365421138231644363140675460994930,28383405301008375200457129805470171807083661519833838046743978269117159283,74445774203715787254945616538280204148,3783433726238289540885537298294,23909772878988867475319,5709671416650001301324402345093825744422082426,696982703330798934589699265315005591983995,30831778246471320627713809648097151,374785156793719442013099905,3070240004454149668973682399106,3763492480381408725489834432387,3464766218393694104091912068134451492134665135787629146782331938183045,1383073708244919693518825412260563230988168,85080895838114635599865756829499791242,33059303711606328694668,25962752096817538851017283140065165,295010812923025336249751438,2337456890013122232409830594448,3466348180898894686956422928274,19797493857452180447155474391046038,232516303317707163190977382066077552642900489334784916556267273370611311613848,1842265156787323367406785075098,3109856504005751019983640270750,3882296034098782459322528667601,232516303317707163190977376079766578521127925055754032142558377136530014509049,113659379471404034284899183643587811327]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 35637510187447907892014046546362075537720363926659928474671291648972288619896357778844442618954600380779358321072993058683936928466545546184640638301018309272581454992766120052691558201482366856843911156595473509986056509933424131496869894798390710927674012585047240343273314932529998297917197321468716213839102628769424308535923946992212253850594925575940246897761750399603816202497728671825070457704658305392161747266559348791204413052104758501860649674662514238227051769875634827445343941633612000688379926592688556274843877315775515563772545140040821607586522051184920208935677670117194535136870737789402214242012147012709216769913854978988705905885718172155292044002649594316432602963037763383470945219387206338091204365024642362090514564467785755548563163236704461321942813995059811070578923286000067458777304718516447503684827967674766028262884059165973681411333712867500570460750978415353253181906996082896623925813009398176977295143446545267910122444197626477635946252602780396159184021836563782194613056841565497007318403438144698942243602901828541965836357847215810173888289698808540678413676019056417901220381085528730001446741684349977472534374392300722135047637982672329987125836631644111326240339912133385505117853450138208040586093953332456986239507813229340259046035834746405306777010635396165895536863269588165279971804254017754486829861790912606928198484668810232098864599044656726428144875410685322846001657190917981690010879596889123833332785476613372951197387505623247607015803119380778900344589433640655222005573129320829838687482773370148922767077852863185440519137888832380372829733783416698607090487946422671826047480255892000754509581440634562348974009926284147561093318148275650509681811460410405388647662914967550501507900429448711672385495302386183836129295266056409408739023425232876799639015118815160807679034957453522202652641302583149872162072980410981670798614572287298606824095018840096650406185723409927711623290451391904695847734945284902167611850812708915291840257870676905619231747251767999355040628811286766677813179234958839331628468335907855317516763163045386641625051918698431127587516177168036906758883148003483762456465348624635103933707660029526574319095838808837182820669451556042265827799414751100676789329500164738661701909091109476276879914289924745993645411500109340613076848001468576551488305433082999322442504830411112513780950716387254416918789038524956893491669932149952777587384109338308073258142549859139418171012492073940788003311720598174021811898055704936814345824530797521084507051932787301781276234909325690503532080934632872925365964593899670167232629889035745956615209972069478909434973336313495836096599318395875992232241564536241553970990821056995577763080685678304982343502182069198192667913510643167431093507192253968468004895851158817844751015482745328207815218267367043027854145703656328112261003017339350379552652165683744478637294703504326290051476170862357509964676889539507267731932861099088817517888270864410566927600377839820042989265277026545283902888503067068302187344486097138809223779095231829901270187115364404018619300029615345316544412848825540200820652431453921522239124959229509059625154024231983684852513689912845948441588769422934221469713459640656011109508792682065886800360423669477591540005765535713863795255056605367284677348120384391542032943290716857689384535405847428335781857895109640595242328243777755616405734165243682553292150721547682760728035974945569612114385077644493496620587749842312398597717943424226487688864139723356409859640483483611488550438066196085660847543313444115294014109038278845553719551389196210566430793825333045125582931261448760326758989020059957531228355074005019515411443939432363017841633277148504286767667005305044040933510820699974963042733749070040511897156874144873683016812994351385535767809693113680116204717372702766513561926697749886)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696941492232277942986023552320022304397322,696981374102783336583550101968689448753245,422944691886548635861032861323393314477991147825536130331895044259,229723357652873638582655145,32617194543530491058346,28383337807336295833356638791903238650909239217789591569033641830061611180,3763492480381156539303864473773,2060145022143431281212756727982,3179178727911263133164805331120,2387032521352242679496432883890,2416735833167915194939288623283,1904773562742534365252618397922178253111470311047486295958081692829065144861366452,270830670784978366701148354,19554233678300153756698561294375107,297428369414349415783274693,3070244839271966386558696986822,479958309151519384916859079,1904773561417048547864825268058601049938476027803814476730241393643386023780980937,2476149696628070683185024571595,302264220284781517201021132,391706724553847431879596237,15603905024176375377996396376938668124186671773605576974610167572603510168471158560978,388084079850313365321619670,272040631477986096472168667,127827250703520979497232601926015832539960773712387978143707619231529963748274274049104095,3464762924170948572446558827616011287549945471741324294747853486463201,5040545601560716992998840440027482803316922594,285334093019179959473772772,1047160339893357596460214546084973417460709825181739667839210300216674116213308043793777203432,13827159004460654736820486876101890863656540394,3070232750013770233668269218029,213351479155266679680882796648219744499,28383337887976264156912280610867001645273406376082641013902982595033864436,3070166259093691409269766527221,374785747035484401603123446,295005647204103770776639735,295010370201167567222085880,36749301299813494135036,284125314881608709078587645,257528356446190115056556288,232516856225855671119407969566085670593556438077980189317245433783336544672004,3070196483124643542324197759247,25962128094038823589387852846209425,34388009943404070902167,206050948117094091949500404585345522080,28383337887975460638793420202510179727949884576303004653461565594898700711,3464771154907537707208788590809862343995158505574166108998179620821421,256314707251099346485909934,256319134469677043489348015,33060384707474399074737,127827189972884205511992731039422096655545714230649609432432578606858407489748267569158581,3644650234838800546445638769079,3763492480380742148762907875770,696981372966730681650517068007221502974395,276871759855834540557343164,253907698650631610280138872415893887423,33797822254624552360385,276871759909884328860096962,2931567749578026543114636859844,25962752021863400093087526422354374,22717170333583424771511195684870600,30698553024673011177930,26861720371111921392075,51652612997558112590284,3464762915934606424970292821266363769492245678664381636526907495193039,31436639006588096059858,37340461887071689808339,35569556421802632583636,28383337807336295833356638791501798014746334326164871570157376781497047509,442483380261466868974721494,308303831273890294772242903,379621155166037737070303704,264782501767774642820323801,272040041236183747312163290,301055737187024657055357403,264782796915679820830972380,2951402603913293970901254085085,3109852876490368361153159928286,2486073775323033812326495164895,232516304018674005264957736693576929647668705225512094346053176499811210140128,232516303910895109898667400160207080348260804619090018108847221831909115861473,8600633083084024112648552952437218,15091123008167146522075523541244387,9087618921352024811390322480585188,85080734143368688331677951454622816741,85080734083947566003203784101304637926,253907698650631607918955630976775789031,57163132643667681455728475384666266088,15603905025985958096615419437464902990454142445056221254909745908201386972325813852649,696981371668389068341547059906725385378289,169496854308714830139764693340192053746,1047160340257822949202885514204114166444222406725855112049859366222283049975021666841962387955,127827189972876968727473530845471909714263794611694738531500984288717282565187561686211060,15612209523925131172426983630989572082039036405,1053637458062697760418277394244034501544837821656930809,1137445807864647083870656279453923267145172274601892346,70273740640532205603182174978589052584851729180921318297821307268320652241174952058375460431426656767]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 316523950359144342156116412276543390062118820875396005170033282977210995770715562401040165753715078491837506618916636748733533369539026842290120094934521847307036385341889669286123755196579351712228333240477964101161380409505166738794468817589733202684957893490962277200931549656409735066448438231927837434606040750098523816174188393967452891194655568551933954961530646075886001123745186866400105252527290438744379973258821974315206618704385699994771515057515783263122136377552828505023743140620360994187176073157420748444623028186033061542166387709718775567218797260113175023083553802849707472295589249266657248076126771917172034614482930777558022371795657653315584255323087892159850581767997693578963481436245683229162419975093504364452518039377054228431984315160430452465888305290985366570282992132874402715431341162204376407197987978864730522822848116060297643200729850707489868574039014772598520415511599185645623231108903318681243049571424186381082513336379390197233221032458671929209988795274300737813879395142109859475965873850804199381825437846003061437190528462442661320639958793762414771477222480013186977554956101639097507560882400600104522419437646267379360675569157493611479925899334464255600406947339406952424991496509625252377041894652771419652256738144017778919882470572542640652069810178489527421667107894030510283623883416484753650677289572528991587052824105534224681911224059942911940943801498720292938710499657452600679953968457185393785317250398986021606499680185974416684023331767199356647487395863649444979243505072343725015917399536243168174171841910681294325861929864435365093065237189277654890662895751250926390115939928241673464630175206877700785146085568270622787264361807235100945452856227436555682114701105558519282908769278132472973792820126588264519403419684441068411753255511833250409293496793396615106836585112869022943628654190101524331973839533258049424804455822917524823363097973321230344260510941225653232328944615025448194932172324943587316650481731213795050897436489843519677860283325083876941215099537476322445449887417658018294954417211541746802026224005489553141911294600361830352698483230346768716345564008146666498768067490810569958764818042974826948459262895559165365176518262609565703178676654666392996373414569370968389158993271503621494591256799715849698465580744942780460547697074319137739298321228972334241925355579906562020410849202930447810591635296869525414621176833625425452902838812611453228496107564211757659971799039855978026550389028035218486506464394682605583932934539103067622822730293223896867333825109042105015361419865292557002948092837657492739626172401800552468138001777984984590176256891308174901861456884250317421541293380668454649788010259735757637290118690333796823827984845914034372022607061541902346726063944269990301223299419943457597049327702730538038896278878170522862766849517368500361876695891172357222218104087803324298901695143595156604664754990570758948363956099080966837394197683247023382507403364360055062077677713715480123489514439671562301485367945108798239767491492087249409212970071732497710737041005014858128024429021198031492913798373383466885556298345295130370362078848233002921468189023311172466811120604587753387304785482847193940789)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [37339633152170874706444,276871612173769171545463309,226095842306254599969643105,127827189958055580973597510824633608798103273759728463839009955546209565180082405023586957,2268132247813176961412035648156,3464769509402514501373839510113075379804288636316008974857342584527523,422944691886548635861345071738227516191985869956524336239738788610,2228535088418015971499210840836,15603905024176264896095456458845467906078561085038687949477303656679587431284269292295,15603942082168832867962806284840116214414081094838785781456021556642958476234294467338,232516303856968627715865476994862528770251552556196740859966582971634522430220,51628990708807206525923301574991090251702116927372164925922064,232516303317707163190977382066077418838435279677027099463385704612213537282834,2060180080992452322434877004609,1904773560422846564996809743207069233506973838999031274293278694972696898415893407,281713808976379604833344417,15416364608281867225941056737024931,8578337480533716496879482143883144376722864840073820785575427320436228556828572240533145984605094,2228560484568226127152182827955,15603905006985725934491754705305529896274487581600526038768050808990213391325328219073,232516303856968629323048729529358415834900826950414331369807717080507622529988,1743228743095197694121862142918,1047160338982694488904235322693680450084898379334752527636122043343514808119567617261055155152,1842262738935684133750389152722,316484793043406868162370920937661260692680390062227088515622555429192115595101987672525495649568328218463920135773145,224885587420109217411242970,1904773559208247051040955196402295742595274616404941226820652786833166162379840476,70273774247568156536207490598334224723700147060191122375648640908639450429629987544672819707974163425,224885586339236506185407458,2080014525801965732132583763304575209905123,3109858921414632362678088965096,76738991798911685016038167299531282260972196413661281750096881,418003357351424356442999801587942232776811076008833217561443081211,70273907746765859311245822811951647632776722087447569184870374785721170867706254168081969028220754943]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3019449549774681760576433389569636592441876168137968558298155154735477408205049833587270728880237958505556865171531378149829075853039742969247653842274702446266861140889007673984765090970268845200961071767454247016773612570417491068678024220101970102778682791038131078548290422222366088648675956591489462846451669355597348578452409365474483545156057712969441562759879438012739374257932562374516526200298901346395894473617855451034849820337369917149504170454451478726596096813133101050299123824330867235352863626262627093236940410397128118746414757079050742730657238463272027689486777360181785849969603059408193263518782903743045512521011706775763565959109625234069238038426825306397065566198190112784060601048163066908156792279439408566185018130233455861974509378762361587602121291174060069754357635114572992495505696392603952431179383731865399481876023472920583040998750862003273826057367544627822791985819482477072586177085842589238324816458854249707876576268827061563547689770167401578764986720065065220186230436229642427845092793259591373828605388057610371755619644375545720763472355030927138784143344990659208716835726915349897616994032085857585452859657796142188287164211077253926227322605085074407736236241595496855101587625879629249000696702247375897440895740075574905508361936088274931042357706049429450450608383600099371739136959864179956175631467984324463782965700279816323929128796166977044280969614706160298486519397156958609706876748715083400645908358975854079184210999940647621199415684870911991030945916432371969082575993852673110951001159770809901586194816892908241704702677136426999988957617168229866675735956806311751068283161837735693909027876881166383330822272609350517014945774056896465287084182983360031526725600958696346471422275098790206290340740933114709905431100359278608851053237965977240813579356589723410910748494768612478429474808302519322224710832046042869167336272733497608440360150165743554118471519144414135041670510544542708800231617902382024313794764169378330464053900189843156568869699073572342344457634574111509050409578901688029689569243370231705787238976245125897090781358011032197642545832103841428267007957586621395620542666280251453784044717485848452417636322246428516848496173228366593625152952203474502336012513584049500774197013622186214931698004719630200544015003435354608725269600561706449971692358887864957366862176393022888930531553994062991549910214609900127947998404871746919764946969307223090585085617372644907436416370491146751404521233660943003720913028111989297360999179471124444324357981633723833297911376132474039948087255229871074165342293704535422658022307304552337980146622509656675238317769615296872994993307899026768984170696202803109190074529147535250527280610710649623389485253915541060580185414011174319684995258311748088825279628786894299057557950146221472226004262173348093057977504474836415006702385073967396649118503166694744262241618606263926815251733746871696434504710999235763863753327336)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28383337807337501061466639679148620576021524397455286634063786987523841146,461847149182795861154798716,28383337873165115884161221135581203474680620112602617436196862810211130511,2416730997464690779602815687824,232516303762554512328712126856331693543327113778717551498564587034747666701612,1236237474771948237645946701200454775748410263541095738,28383337868229004290011617807269146135808204266831433488087704246833552701,90988513391781365462606344686618313173129752943944,295005056854228226041060683,232516303479475070716667814888380358648784286195785694207440110529141808209228,2139382856949714265776266059086,1904773560422846566642314300531274277155572288925493636239433964585190229306940854,696982698705854903083654755735878830333374,8578357879243029148260666061817900121908052060177094122351930307232387679625577364866066092563937,20991069211790509862791042483781278582069035601478470658603498422330425892145884768729113528665602951753569404610403938246143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 428826863621437648113355974588261384890494569494979280888570626474489432440333425016872603814706174955374985809276499524485878104365129319454679521113885796864114342912446550893297792967906031785687804987538958700100320307157264537168838860041004038705148422730019169892917326473385651987368328005336402851016357947300213265718178439693480763742109819078675832003368461993084750888957311837339096282272138055968143258857873356783277896182877633825258375660857311685215185684777607336696234488510130073785760648809611506560298026026030531919735042606828560523482309907368219873133686965869837538306719220712157261276101132320519106311313127167110083855176208495907767557725675269594864305284781663060450415944830225316173684226392459600583217400492771500677325915091469778612329527871812240184530608212037002923727015839239358217052292031434204452910142744914875239174888506893381985109674151740773331281769691272238292831950910724252309729190952438263864795173298193315002402672011014083109422663613820629872052419010650006245725037144717142811495048211288263302428280461576430488430742886468844370523856243034606638522433495393374102463428753840217819679486042241058681157247436796250055386062843272675278134970113795867100806809581869802105359892776853995207167814656224866185338652487253028001660693483272335701836809804390972417782486799670954787930842986865623235324788111757022358948140610903180199227898516887975112287160675019193219235522921129789567026228011510326058691020546243440116513152810503309619633397319974862491244732091105296436571619350830301869750006932466381330127204498624254714039701035951625943683085479983496336518885618143787599475272076022634161955416804715463818581081519575997854348321482743342640226374349062119058772859821919239530238883043783497920165020062680509180035349889937560401603764004470753401937405596174607491083529994807984152390965122620354669178744306241034680139634722926970713796642857111901303507446487949773449621328308262025448857155700613870565393410016431034457633524528479058296107989334250352529808151834038353922129545547944662606243010448071882458033464783914162944487395926415939981290409287173000241206906288453933431583903369667215208609825536532487574765700250416191428430955640594269741663910673077089144939278737556256529408327285897541928357766907755108403359654051383116133677368334163501646680111022247533293449734945072191533647764260313538276940570014682246753640986843815580018333689771223660763881410337811887305967558545450780766836570678899803713642956060052243780595780928848292667958170108710274831665047738082783059968168044797949776111663392070530419944506513015300334363331009468396501446661721007822397558932918131867117962912638494773344538049508377693482910473022141452363483068975004111632116559708848646227116661191991792153284768139522109089441079304976709783681090868422094164285864478878207177)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3070244840157428127491186433559,290167580598400093340868120,696981373615975814878518632712514185764377,307100807313395377035976218,150907894869622587603185731867889738111368883314210,28383337861639954922088567468738928691870169785358307173743801392268320308,232516303681674670720297613348383105660361843033109022361609467190803778412087,10385851542738602978499239236574804,430393531643407235837730390,290169648056909019190173272,34536502762275232357977,3070233967941727076852239113818,374785747035486605189783132,295010370147117765495496285,461828554846755158048349791,15603905024176043891967213309973342580654449658196740749128269356683648178451030908514,2525695107773648283055474548323,3464762920153063993436779036485214230573048682033801062545420236791397,28383391821033835980182466197461653149112090922197518024165688737700683367,3783299521305050719057461845609,285340734711847580704874096,83085918465290621703733542857626164850,15603905020556878400817495752853319174086480157795243728789666016412965130155743682165,379621450331966117467987574,232516303910898401510383809169412743614861703948035959526404611660183126318711,295005647258153567937764984,25962752096817538851017276697386619,270826097595949486737202813,25680461966938727554687,22433835080338885353089,290169058301530614695239299,3179155757435102593695609921157,232516303317698935467151842087146273519424711438160197239367961021804712992391,422945697620492162918999685890674457475496941413957160947717938825,307100807313368986607197834,23319422911065019686540,35420883269812655267470,307094019776269566512963216,15603905007891014307150657053892979530281207909926781130275498289598542667753389465233,20203696714369596246749858442813076,696967412583903371714232239643079863738008,2832519253416520878227651763866,2069076316738061166547399492144393844858523,423142632894712304760725148,232516304045699780551537064953240699752866594979780972293143162070450624700062,15603904997033076310742164870711828076593889226757851999615227735326152788601234955938,28383337807336295833338669628023299121570626809920432522280109584061210276,275666523384999464892767911,276871759909884336914472629,301055737187011454325857990,2416716485631804297076852039383,2030447760270347919835995938593,15603905016939259372732458541288809841302766313975239985043475853582688557106367209301,212796772756637965832396633,85075865770817532749033080858889461595,19797969280835568491471316520968028,2525699946428766116524559081310,28383337881393442581148096610869904134516835249452745335623064312731311967,31073919280669985137337926851469152,224886916450593578097123170,25962752060549764298607201159257955,2466271563903627561574280109925,2416697142818690463012472659814,220051213172135061398167400,3070244840157428127488770416490,307093872184388361979371372,3367435082362934441677360340848,29856974723800339592247008747102066,224881454268557395223289715,232516856225835917631748910036943539618102495002812690499959480639528287248246,691528879971449522330355999681588249730936,1916655063575693999298098441904903649042298,3644650234838854613822638235516,1904773556778589679343291446001952914466645935317446212468786983101564479523135357,15603905024176706661816101591870932911874822690184380498354368670131312823558623633280,134471443490243762224105332146567265596027457281922,3109815400085126236027799543683,3109815400085126236027799641988,12668108303944356123054875530691712441194782597,374793864827864733374979975,45749042318667342389129,232516303910895107488235813843067812813583932554911709378604831331764925276043,24015403058946036131662312263229324,45168492856313384031398010462060670708096668861948102694748748809884606351,159656362792518642338530881898655137691488073799815457697960819865838972429670087492804534,3783299521305122741461758975928,2931723701008756825879321255865,1499405701864064033469860672994997311150569714408158962232961319945268146610820172504084946874,100622111677499081751920271184733587475667807464090463039693963328273603230588860003690810210638831549,1904773562521489742779181312441817823631705908936589020810274110231210397071744958,295010370147117773816504256,473917517606792294112370625,191031531319292801675960258,270822702007711306288635843,3109849250008075445639591141317,2080014525801965701904715870424972638724040,3486301518375749376228381958093,1109328481019049873395005071310,28042221911050895466448,128624633983424574551147841604515216811064440692695,696982703330798934589404045295049543491544,1383067061293505664172038543854436812234714,30107896902154591838171,78429725772089539681106878219762540509,15603904977130206653180243525647986310363215457711211703726887128619844663682166562782,15603904977130206653180243525647986307439944535989416797586040590635338037104761511903,42959934025340403619418888586132022550019303747412817225960293763014336480,44726781090118787949002186086874941065846787644288436184081899964306956257,45058064914764735010799054368264238314816373533011494425024325706373308386,43732929616180946763611581242707049427945760610354780206433121055403843555,44285069323924191866606361711689211464141849328128411130846122993307787236,44726781090118787949002186086874941093098720302347315870376524543630942181,42959934025340403619418888586132022577271236405471696912254918342338322406,43401645791534999701814712961317752206228107379690601651785319892661477351,45168492856313384031398010462060670694803658618507340923612301514630111208,43843357557729595784210537336503481807933045695850626705021096863660646377,45058064914764735010799054368264238319470213100233239130175606057117589482,5298052464786987268287928828285858423611859224681707270438585650552811,15603904977130206653180243525647998284446130131576892029456783234782599580370656698348,1904773556778589679343291446001945607538365780879222790434746355494529255549837293,1904773556778589679343291446001955108771042753052293769977997024904695223732314094,15603904977130206653180243525647998288831170315908185831216086575883931206981265858543,8578337480533230785168737323004651317445676882372407570152885105867448485038890327678124401238000,1904773556778589679343291446001945607538327663272520425713951892889303298055905266,35420342837857370808308,127827189572650652902852554962510602404741384183791488596842923542489472316199053295820789,295009779797226828402892791,2109674713858540388438228410360,56377825827973983313913,290168910709783553533026299,1904773561416698025770413136836974241292999042980131922941970141290633040830668796,295005647258153567938289661,25962752060549764244564007510253567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5608074144294505456491809714722448082497284953782254981100558899954604709193043842670963792581891431547081042155158378061283063572426797291832551279894804141084898708773409536100819705710379384005691642964222499319393045901579217151952189587185674103725649417040710485345578031554094365918500572102824519035673818057528129031023550935620890369561333440234043853378082310125240493061720331942096954796848640705255102641897728322083913529255937324861707838478028485087219538731148232966821372161906750285807953914743533349897044096015908928709644005000254009518441473296709715304037641347071803581361416738944346308419367508301634927741846367580369168025372036495130615305615764840414396564820262101358680779585014329258415812576167079519089479699155125311016398936620022598107836524830440079135305208301560148023741729960952826113497977068668596110550656160648014984027344962187829709234882689160987779534741626545729391483130964825489525398840356526995752339308331956675877557461020162503296124506274275058370877393277201996297492056799012942357464255273564363823012110889069796003617485790291554509305116903291035232095118990588922929313438285394800845229422117186027316470152952860157897960610863947003431406161038060492046747103477721794172642239999321193495683899068351796035804776885043107259364713838010078721895358877066663542113987643105549825016303241764786262465628565990838967749344420796342115293031960401157483817998921252128526550022652523626761608018585114769706760682276441339416424868372003327598824663139214389891265804157884574237449520577196072367160882942482650253671580839639753168210633656067625647900790657567867238594860820554604762568258427731892022754451145472617216283050245163946894328579294928906512668604889562280303455431465565549592098949921771228943650178564445117983965253302955434031321875795072778106589949838221839531856972584745816117246998987392349120399902613966266095744831476650613729024455331723493251229261554356792439166337560255389444164918159512033552246212273924601652405278819169743091100197184351618844965271457132652519068068744466580997774226521756208090221860265297825521866443385590261164990326504476051885433784266489867404819201413033440740023061573448367057259506445276133640404221151669621953800473811137374122853016796995774029454114328895606587811433064002623617283154230257681189483895359829430049215401062258905584803318430413818809393606971934386705689771394797145755123919587229567659343938317234881900122322744928882993566096377158135091802514927436445233609589678156542469800760661974395897060947001072147677131166361072842133382105517595920656890552368326519017902625518548937841739371043958552627033766330649588839653244960213483938077309257262719799579110377613799790465599365002510944875825223595802865242080476738500862806524828430399438338796338195694923777467075327802796792251594748742122905377800316609670412600316493944659039259355616259607311809840537655493401436361839755123955085639409217369981382848471289951567663980850570894671321643137394641462655072900502584923580795904012956381951403304082107508970559951849435665745963040423808735481913507734325100216631258351219913157500289157407358427126314161847890593759675674171456405984481295783769830224083082151705772980431646695748050745379754761776116121401676908101975873771420791527959131178339991123546113024475835788163362741667947064582121534428913537616486335664)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2020532149812370935220287971328,295012731564508997546549249,15603904977130206653180243525647986310363215419593604109015367099852112900541387055108,1916702915783829464412121803398435084115975,18093989320935847619412965905244168,25962752096824622490822376517246986,32765309057824266592268,2139417916241204947792704413709,33059159596418252840975,2466273990020326920764349259792,25962752021863400147132920974188563,3070215825937757376390993780762,26861594019615182004252,117293357210999854917371566770408546053755241865246,274490611761449387114373338842778411042,31879288760580645822500,26861305789239030292520,32579707519767395683117015769267376269532835853268555846995857330420195369,1802652284751320821610669875242,1904773561638052718893904772112743013685038797392552271122989490061709835775156273,25962752079892577376412467714367539,232516303964754110725379343163911916903888862234759596710629403645248088580151,3464762915934606424975042835408495942614345204234151574667630868340792,257528946742000473761554489,3763492480381300654490329718842,19428593695814069298873966176919256718566806591820830330986762062152555137244565774400,31436566948994058133572,696981374102753636903678039636835883294790,7847227311589988588559866300362485195891549600132297793610,85080734054256348316190362540132573260,15603949492857242881429774708877756186503278379885341949327264993926833490608742375501,28558900509164714169729298610036815,232516303910895107487720865409417207942043522816622702228311778309289148325969,127827189972884206174762616134027098201393795244840218036636487787165086424373819517870164,374784271350003903954624604,647965423574076781441080627798486764691549,20852842771282268052897047068254303,2129476915979868876314823565408,45058064914764735010799054368264238326116677785878362892799226299206770785,696981374102753636903678039636835883819106,85080733578840224238141605506566135909,76332696027358731559472465848619419935381862355550625459970150,308312833789489383155114087,3179184781838457049551477842024,15603949492862544083159258453571211424278979347335131218174766019442160553634663669994,46773672863008129773232949350451117808849588756753,252580904543996712395385896879654740245,824296338862072477711730861545337659190376843911376419737753018420528562919746324728757086488646207611169,15603949492862544083159258453571208427835024385847274817026234817663157040091501601175,10714357137377793786161110913136909420047373123307202469282169152954526718678793186904215057768862,188998433740735858860693660181750983736582878606835204200901956967877324068960502857769383,6752635609600438405201702326826928568115766880258543352012329899977189808610699700629264777337482820061143479,70273941121563793566494694485734090688308603255768762463945888285813541130057295154285245727855518207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6815696519205038525136525848650958381578456822460966019601386035965367141316113987035823471557572710038640635837361282247501562980824754144040641665270572996321352026201280625099018037097516819555787369630851209259940330559196623700652181867903694942469058177171631944558852210641967177498317031895295660611987641266169207558274578587973935517497482739087498171530009650140265680357285338576377747937450869116741502003475797475573631557089202471348991769386630697681886454033324464530177734921515852827262823927692963268854797670157238174045502997182448700447558993212678916590545050670862050523361106522340439977242413348678360181452392471188355424789561964154789373941452268383764822015023238809613306188012590978087776793335352465057098617431988558780421607318155366727418810597102263866789272490712660111778759457693410247658618969893381173850698782907516911500469432437485612983876880117965850355447016962815425430509001633842999776221807509182174651662448274524344207437984572448624086211760825486988606024174642618395391459574646746034379758635630576790487950940686751791370638575184869101583331875215409183994951683859111241011203957534374558863100346465850739856926570129092642104855876005137618259410032758666753912875699176510197447666304016803740607987387377946595222993172199624540065480690288087786559571609781091940587208955867527199021266002670779362950817479530157632457081672585383179622252344856567788848730937046644914084361466834190065831323544052276181486080825881587505750739982396504541648736772024927219037805786982362141899453306786579616836503279104246172972047163158773482751911573234441445569293124980016084095101740066493638467955308902997151415893762321598995478281494919379640833655262400837562174561986912382448567222649912533601837924765329685183407191125768735486131172073332711237372318272570766774178610156548099276945172505356001799347807978749757600751105117316823980453368062978898910866218508629048378740295566598039061857341654843184014483216093244210021546688504415115802002374547376816323282198930034473517429767777727607044414471587164868192193719575721380574430586991210849339055610562572559946079674771770043306737972092676623588546158027521124396707626667020349405040646558648366232252589610934126272524112543741922455746204183357374491385452079379959352084169591684208498513592809892986007351579016097058817276094448896488512160934073163660461968837662120125409707011250931105607299737882527138164193251273221806044127676071489117631768059628193513328916663715970249243304313910781684708509035507914057085616503466041024100439085118254950348535238979768567088921538912225981971297074191474513429354896297752146376102097991600310381101759955372957784190784803457719392229475045103196273818536764337245152837880904158779111072320508024803034708078766295895541091333526244418539805056122955639869351129111044289475674494349170649388076686425062996862161852617937672279771042238059533321606931199414891081250044305872013403480080663304170920242)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [229721881895335532666102340,696967412583883564674636817351792330416722,696981372966730681650517068007222308414035,1904778990827947203372067447463437741218833926987056366996368254273730619724702430,28383418780981708702091524998779656791171898261862144672294190892196995897,33059303885337755951932,3763492480381408787072150283069,22716853391917377047885653850891070,22717170333583424789534391629161279,3763492480381246578311063053121,257527913670236370182447938,43843357557729595784210537336503481807933289203620205030614559780872790852,16949807849846022768095921605087410016044852040,17282643431280419404746526927561546,1904773556778657080860486713891293622091007104682963962628787968311985070192632651,84764543922822245300219630038130859556549247214360581231270155573688997739405467408644372625900741453,15603905024176706661817747096477296971303399459454745120546974301386547743364198867791,15603905016934841688845805959839524900170985236339711541766522704571103263246970168164,232516303317707163190977382066808437282377331892068855841754914354212599931750,127827189572650652902852554962108303830545467609541107923298601444000257156080731286610791,2466234086612545340366073209704,15603904977131090171123467542322092942891305629788996707297914553868508947200904962921,18499667235662476670417514005668714,74445773698568544591579645105014907755,473913090099949039000691564,2416744296976763952675929891693,1904773561638093185146398254984160179805362128967791365994838995875719180901589873,28383405300998732174396999147995906611024665774356410167335169282341249907,15603904977130206653180243525697095020109184749899713960369269229546262799088052249540,15603942082168832894922751345028170868252876738056112617178686836969897881261162013695]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 693883847614741319341330651210102601232638021933772386187498846243694472465319335270542689962613735453987103905452926403568382464752475881197511118059062960253770053646538695742406054964600612450092436219519108623202307045393034540292306368545939954867556391364510262006953086696180439028134502987403509343086592339327000545921850868872642649835385612862096333799140705371956984022947722853145588410181660690477026588967526693112008656591197594496137115087478965474306181157438021919985222114006878881191729528242935641758660873778607716160156949144778572861101735336497326785943977770599733308519718625154024093655913758318066225427453217658124327991597435944193808394992493860597012329012746376595681431527319522260549069534817555678101476902573038975474203171222712604294475228146534246643464565122671594434360829403295980880427956719092575224552080270428147155731210442121856555090908896223069150733428931917079409862515076158740384105901207222124085392521239435328978634838326172949484799339439575513883917715794651695450008529282340305432871848067084605602209564815914409396523483848495165447641562707237702087673819740940809738402182411526901176630279840340959779308263656157700481271285163187809348447267318234382821610668659570744995083757757830445814595964707634949248719820128298095454919427993913776448446897057611564559698573370727483692272042621286592170149194616021861444737431180690305076072228290597623808022369650842099494207862617761150698820314705778178734387334130098564304049734108115525165802075727961912780652767626394871449096715248474452655003744592035248036208243657098128498469779133524087464633131028447524239893929389299265628187249388591452962035895488164877900669257188231290866434705581507356312778451442492072452773500715076542103701980911592491275582423805812539850444943881212118502493317475174772203176262058223010840631269422741201300997316382589188392984454302353978740889597878262699861361512548988194272991426134408427263528540666161519290332561046807568803597480398076939989549985895005484022081112267297749465804378409612707900564719011049149154720840979125858691733050654399458983378911145054834384718014188182431274016344522257141900640011720380348485742242120391707025497570243222063519846051921914393903851246461309938025306000205940983478529932767057181393672457072026648081289105571878576281859903679656104193416525657355479528151455785938745706934647934389095026957501986345027460573217026147083045200462677835398376885153119897140528132566671917177674762660567884329613547999992011327295414512557426009930723964932225184120447586862064995922211328596920527628609852683382870141058116317945171104990483087200194728067152919622691716256920349749850231360776933501167375419522024366078842916721556434286227022315252493109566828492529256715315937866006475145766109686539416065352176321487132436308958062363340280937206778180)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15603904977130206653180243525697095020109184749899713960369269229546190734893722575895,28558900523671824005078462306886827,10385851615274890025139938101011675,28383337886322523281906658101063466418931745878266552332840503374664082687,3464762925577558799603560111615150323611805441937698038372387544540488,270826833519922070271468875,4107749086650344785,37487135018548069377363,2069085621334546745573624044375286811108693,1742394607262568984937386479623791860786520,14273859983486418857296028651629762276693550431,22716853391916786698027702912460128,256317953139404413196346721,696981373615767788967370575634326090687843,1535532163401129720856393534760135969645925,81850871814052290831624681433315358944043824063847,232516303910834218395438879129879547630905721566223309745826697193720378205546,72450228210301701258760147431847208300,16530282385046878004592,206045106664249728868890389404130747763,206047540553361057245848460719685936500,232516303762554511525243104726836555772334768926188943527385642861617122026872,31436512846421143692665,3464771154907071798632446318944233027973351000673102409353445784855930,232516303910834218395438879130245012319444487235402735407831123624744998315389,127827189958051958384584065127565686321153880266430829197907169547866503999157288743904638,3464762924773010870681376123253512087799180269335536233697230992614783,36749967916137334842752,276877220704646869425497473,247857392611126455057884546,232516303910895107286853609877043824912724462491153881256757897924019814835587,28383337879747937925747175953297999016362653539666361645449403096896546180,1904773562521489732906153968502605295490045124291513150567920132799484868034471301,3464762915934606424975042835408479991634412647900372176926746983966086,232516303978294974156112413329735350580133670075619709173682206004698573350279,3109856503267827205044978918792,15416433952269241792575318232868233,10385831759876785952599403114964362,85080733846238899648816541357413541259,1904773561638052720539409378476802442261808067757174463728620745296629641350391180,1904773556778589679343291446001951453901759694774609876588789929181166125554378125,10385831735697826784416854743262606,85080895838114635157125884663571359119,253908023169185266345754480522927449488,18421373885451976025779508284618478049950410129,2371654503883553381210200949330963954903174632790628692605885091292220374251382162,33797804233626825139604,3464762924773967288581197571860377259874099080617190601913940690511254,4090226434055945436083524838808,85079029856433517054833878403169953177,1904773556778589679343291446001951453544876986884193240453282020151618974746191259,85080734083962073555761030621012338076,7850815194895731525790035860021832720237733278,232516303317698935466710381592766866387563716618682739046475506469950848935328,3464762915934606424968099319827062881051151423109436713340892154340770,1047160336979154148580168130252886854875121490579765652852268291223558850803991420275160982974,302264220266747311642551743,2466237717670549623838492698049,297428516934256595875505602,295005499630151183516181956,15612046167785894008101201097518173192289134022,1383048448288016104295133234158354526152140,9456528729581837357210310488807042549635917261,127827493537123459247283214303575517425104040139337853361488915019448609122549997700425194,760343311579483892517247145130264903526661259598407151,139587233524107021248928040063355519183711330739696,6228732391651729337461586352854599748028419751446366299646,168829237939747288011665159641523758591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3670172006922940408622207922838939797835174761674889483825630525231296516697684660381764999363914130614926435286573281829462103380797144361533898428583263670360947508550900657706690630967035643121602267472763328048362468820529331842725541557132528958800821723728149995477752164929631448637682856337260826956556681264473597588811092337960740929453885300938082338778575840042643739471978464350624634467253643082379378670308940831518084110347988084162726627132369764321485913054954891576610371943067992662216505657541918139816062860661044207895162804464698135514211035005234463458895965245304919579133607895939043261642101552925884471151305425854776755123109061399328374591894898361299079039976689586945430525621620613033504781448973338796781197268300746182191867819957581951180616272453514241024361462543248016747954291288721617736671224160187557437143124777210789810145420493750210681680338975275530014220549818044161244550551564127900548294967676830264976234736028738170208264224302246938834411647228887722805940887050149445874544821856105772034900191160939272216207893841413799105515011547860989579774343497634535845173803194768065896872179258679553057123560878916361324838420555907348377108390479348686265075828621502564019191559081792943220659055756479565233222046746345047248521037210725726917663375420130489376967076506368205109375535481359755152422709006228358145033230222779293342070722320006521306628073514056292309367826763418394828378440778991980070679910972083320741204768636087673409727244462257650594204655153815526466276333733370172060019875214938060195771257955229091466109778338529550776649573729018667230484163916251868923861912805985919699265690691062638505306202876739207837967501333062003439997629334873031749593569320239556977139121367937939333789817327934413889915286929475893120228223602019024341965974576507901511632536831865600384173105782032740781694410231865572591649598836177783641565022968215867977484270725623773663485018672464362762443194393739564501861392347908322971072551578759310600389740286725612369428462545427899826141237565019165269720303569173728119380179239325567722758328064556247610516071184419341473136999707752547859813304056372593702992634122907148519278369394750416766034315639114982147329770102446688849784859906295788277120477408098676077262530200811327189352149075507126799066148351627795207126321961990999375212215149429362295247614262639366448202277943214715842187073137834711399705358428575656971155019667038387236650350998882442849362489388261530532058762832441733686460083326801366383388020065551054628511689813383284161464987093902207435721751886562634816361988700845701776754401100364070381436362730487519920513053198593082920664827709439854306908593267150208796253441009795432885061229882926975385856085892810714799467019931399649437368156269719067435969023789266928132150752391361754761747474648688579509625102904558577978143634434099589459077401932226872794586179875814032461916140811573773057594673403274280046509933004288537525385253803189464413728158593020928491025954051138973879210132064996580)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15603904977130206653180243525697095019743809340563000141073851595302142542526999733794,5709682307679259771054361996924131556541343418,28383337866582896591443476430223587977646451208318917326231049516786558658,28383337866582896591431503443122953455435368347266597005518146977879992006,127827189958060100015858563922556406156037303634951762243703972400025528360532845135832821,1383056426820046711964606197805157304739611,15421594493904148774226460546105552723888821015441641934446338792785704910491518674738,28383405301005964425466096795154421908862252163281933986010567178802079633,232516856225834272127191588830170901439213484072890152054275002394567242590108,422944692965455428549972671295594737280173365637911195122356103113,3138931044100571780500984018766552178211934074235711268817,139213740638076182300108679804720698528489754896351,232516303317698935466710381592766866360341127265007661967782098265343838169082,37192960029470453770236,1047160336979154148580168130249593435206308090806931284851599138837063776553179943499192281085,270825063713431874027038718,15603905015128461650169008403477903609761547907496468959102818922544971148852567386111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16358930479745522921817694533394155037075485032716167476610987003712962968314378757567315543439151060886240896363664243072576674434412573205258265201186520099938673571385006138286637462984293680115278646515471926172022228810764017106456546476153136484212361491576786925009051383096209958462502684886010577046049024251489971840027242326409372880708288417990957874671274305749906285876280129964829809158103747898529430637175462008222309982511565030062485561078134049464793565341122051768582228968873593882686821280166221193469025922812492092891402867232488868184491175757241614635616693340303633281270084220739294359067409519062325880544328622751169592979553905503481215463651088812170764882274586771360914701065848532377905870555052562884276553575551907745618190681900273719039701130184369839449214384500015808691627201604675800972466690634684997668348210450496066994778320618109049925286823582711322757748524618090645525361769813866539456486875327219571817040479919928997123582044321047474934729656563888599786229237894716958637890849309831326838336515827849924672308494320019266358884157607216914642941055529471195304503262124680382727366770760222958398012821217436521254266072566691368128864056661180257192441239419569333410304384567078684578070898559404226271826819697219575772450000572583512544790264707142618539239594541239059236808747486490181590824995116900721722095595468026024566464632341511276992148904167619498974001219771410495743590668510919693997287325410328520950340352089370790120538825354538475163064434291781137944663024510893227279887735965355962260787768395939518713565218187161918718914334518575051452086598623546829739594012446134027882981580950072718205843524222550317371611079992206559565743306164610748687872281740527945392635271106130458698037233961649942143731585152126239519303789693039258607049633278605683849518711919786437307757613370099513222576871778539018991707115247804636605797488832847014609286924129151434168355656235435601220919831646815681540168082467959135436506535312900090772226162107045427908539221600551385006731660688555708815251675160621122753038416349295888558101469591026854379171599194407455272505599348502711411585846794619786020908181421982960614611537812275689339662211770711984124076668205537795255341433011197275870925307952020096556899575554629135652071299560143015564193490818511734456264024369888115533281946690933858720617437639647829310402969857052725249208245264152294205555345120271332965366803586522092906488938739419916608341820840370413181297213707636633527290249893650966398153972841712407325653864554019495861448377755716511666098232837830190202973663790875484034087726009805224431416962142050811308914263601468840729719571218135890103297396480644166950958606793244865258933290004087633778301745363674156432298273531605615385032491755036801970561745532714287154968396126318769319874422600)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [15603904977130869234350656010085337828043943877427415694554056165392462267849655625731,303466651949645713753876484,1399409925181498793290914674719799481509894,127827493537127978841940116030242999632723617357103362351715271702592873773248706669094929,232516856225862245704666049332887268306373912049999267677582623520965633419303,1904778086202250036839290700815115168458271577698420035737847649799158373154728035,682521270343203079450472912683760066060590116490225939,232516303924375081624765207436246299364009779841256327380835069306986258409760,14273783760237202578334563961477062492377360685,2476177510334555939558418131375,3464762915934606424974312307613618688529671393253406886449413756987884,15603905020558314233699879988814945129990359125092136559810702051710574645379834227188,28558900523671824005096063351302645,1047160339893565085026852468842620705788845146657677342987902637543140833947435950465814014461,35420342837857370810879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11384181023999389956390840575409666345216407451326342204607365893536978469625097160830009695645840734087862627293032184348712975925111269600034992682768191157381306076748463568223652100159414617795005317830002405384642312667312231273713577323897919239840309696176003144106477841620757186830897101022211436080001756757423364218190006490115953511839631882347909597127007971454157771698629943725566453176377200099224060769498846170471584272484167769429227622921451689688969334422343988317529356770561188629803690803834643561925533080713805198734798196311906318257120540528052765177417702969138411368174842284780497454054016376426030075118074711622279059525369721126472374140517722389275900073643344828893244984562108487228939547343808013894733656888021518645309335417293436731183444528162101425059104689949214772534929573296549928357830351522516561185923683070302227612146274725450061537751462450187285286986833796056864783579514981406458282817342074309770898404116844760870372801602225148812884077976237918090870444632311773523054626103503429089061237212130133602069570497056315375139709248000885996789468745364593564096731389624365475760590279438972083973608182407595719207542406931410845235035635986586433387954753540630727262960626274216259193322172437639008370124216946876186071522630179002341838579280861574016751488844397554566208249262003351772632419142045752370349279547879894960192744816193800286031318756112128953953657017015334508271796032526384924629695953806900238746697316370057213571835566637359884301252919003154168726459597431054364861105201705067649635164658256393011899018379745962750774463884148994623731626154323501105709939069316781686986487081255647266659039629139245735309844802825493422593340334950935032359621508227477981157205895350640351194181357146416464083297485256982739552076623289886324195999916261779053216908024848159940951898345455349029235901523639969331210434839213744815812201271335574002738647288753289474202456346373006171608202709058747745409175905037922120223220614857299394212411826369305744457299180340795886822830405839693466324247082631035972830367088314067129313845662908267599647038165368542146982338398786120750081717155928779634204063646741776585651988213199356711714494023251235571486226981957515325777597680508569572010797916147928852380391679321135944209714528065714253149264209898200535173567045616309997247014177163473430148031379708292115239657179097806237410579985804745964796994099466140717332817183819149358816780036258508014415268200380857099909106766121501645207031163723987298404167489416582059408182008412798749581086151460843340699572183353451674454068732600157024544858115845177105909311065989981512633799001447843142322160351233123747336691726612495458798707837886613526536754842028492456468688308561783177124361964094133268013307660979932695437494339568830668253264862541687784084781863484453433137728)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [18499419642818473251706704196446724,85080734004733911041550745019358292584,127827189572650652902852554962108573633582530616080479107861222994107452667221754855500393,10385831787687245000189298854505362,51628990708807206526015878984180309477080565772690448788138959,295011108070930515604155344,232516303317698935466710381592766866387563716618682739046475434405756519263186,3109852884902137712962876287955,2248670961509864946656350574660313175960539,508576638474360369161138399699871842939653833831667176279385693365698630110512026145866022596303604448138686663699445,28383337807336295833338669628023299119574594266487053835481952048452119549,232516303856975213952552336274386233467319456406823491411850116296999374334975]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 715397782268816887405795996050228172706245874590132408367730697795336603768029044444688244634291730380665024907282681805461269174573588147612440487401373467323592633157409574210409152088630758544026956767818170526987749379182629696857386956390783007295350519385178413349219729205939275530545929774779111102043123171986394773580580363942835296637088710359321513909843213325506631246291250244707231300827710452725822552054271421678637922240210069337478180148172191921909271037250754758643722671530132854326671850625409452966182125726958584258974837475255436933241964429645916016553145425708534044404981738579883272148433680398391519419708242294109267539683797318168140888704658848328684073483375619233708237999802608347770411074522810055230016552188328986974868429769568428976952202785553631687365990052695306701539509029247500607113881633435208847701483038087026627150219357274236666656711265185060900482255792552222763853712578998010102015092182735659401239055848513906363019929511813090372135467363012333426922684888746788261698374775885082071880749361803642454504481031812316266477675788459642302286648214982870624713663278119837339745552240572122600535979855410991844565777802234997031335253145206355288635938608989485938841130128393678144075042838137853308826262046376210096357443860082919643515855016712552092480855368261794392434656681410623092781701138691075344255140225896993562041980518193509200082842989519419323316307892503967010474420895533447694640198614321448350271163152860030376899961005533180436842321214406386144951482397321064524722823178127696050704538811350260735759515739232241052355883784948182447940886668849514040516778892856091976680879249778951960730967738590495903918350361757124970823628562966400689739264750695553361919566954235966139497333284040704178674479794232502161980385955046491404806681972870383193403872986835116423440981458814528825593487519874954462080788598318773405756027452552121125891190254233946556973886347206368951851788785220699124695144564275869955228860710289517014603332165507313109617940424836383098278035070196918048439943084952056422371326655953836495635772163250957796375870595476188019604348968690222137467583982903780062853464551606478600218139441965330754703133409844304393956647304367305346679237988311648739435930868345706837489599837927375136725821755537348842346051890937118689460280231806760582694277064924458767375810990608788820839025207739518075792232942840775478363170223061064935101464276325617393119193665200114092107032388109987976545986955321625025895684403854474004409698406135731758930718798371397746414714314935438884465562306534649665336971196826739056236342304824364186670129857370006774868815385929094419658400866773973206011611785658449096654925581105524434792993785020352835212842159862786541327592211772598254630103936468721773629194985074499398)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [276871759909884330202278912,3367348036162021218834153352195,307098446130153936842042380,270826244305052601908145165,3783299521305122776650426035219,28383337807336295833356638791501814346970393987089445692100186252516011028,15603904977130206653180243525672575090725828752697418533367369247754907367043792546838,2386991415808124235677608487959,2139382854588404916955612621848,301049243176385011509767196,167502525319324692124102191981284437024,25475944480814817207829395441789987,15603905007890904027501981119356553325050992619841847843903370082846392172837979728932,114733454310287781233566183637665365503833002552366,23319422840687685446704,379619974628471217819823153,388082455365773622042766386,3763492480381300689687587728439,252571494337839955330280902384207965240,15254224195458713541794656292777017,696982703574227463913890872693261050293306,3109856503562993133414639053884,2466271567593102496904482958531,353934872533978302905974837154210313350415,1017791214406333026447228085247235521181757004785003831,24015403004543193405104728184106314,1611755414727234872059421899379363935595852,51628990708807206526010432470195921192076783388579114479693310,274511057103851462375763489957272792575]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 893447003262665820824520827269614966344204297536898740759932915216654247865837153676746067234996596054920453722595555228458355333979309888198635236991027859683172120757104795723654847739311467908550722768137656100834431918158822099437972786367841236693912457753545648831395219569237336621979720315607299177330585683315599692197671549408909658933892563626427629833524751729268089278029189199598143542241443420181451445895014951746455527625622129390407536229437064128435512098208386069453259708419014417196813784375501931311914860795758572911942775792019412331272583107377105399079073251667492882885105978269085617330817713875570425287560596352333539062726412308286333330180105974605063424809403524629234391222769137586597280539100353983094243469175968629130613883489414392609325698162804081253211788401937913129914883483220404995623867490678157709320227963049901923413677200847851500783918155667167991925392356738120658312215829668259107461569530996151683903020095306516243511433688539946480635259154688247485888982070254447603742632374807252195627185237786410898526366580496715438063888259158284875684338338536013893812536992036110372652756765541188839663972216529404330359847414169735497783233476235994498147305004166555404521603705011335211080239709993980100395544540462257093362801561361637664530999947021662957624401240353020897393947888724968304593690283476183131632534776637775766458428099503601429706744084733104296252955144860397699921960307870295884344154265702396989276567624931319889764633300067811456480924928312553192084090046205904522721097681506306723608538956922142482331631020727789624910857994456624159704113124709724921408822495955924726221408819137499099204667720313730256424855374402008586611859236284992615564130864339423625530617886534266907151712839097310229880267988695530203022444858147550515013533050352745737521637092284695018322027405359041336959307691444783826077790292142857659251474416264169204775233439788704975183119959254634360147635549426232300303493300809374502729578988211780431283881098920748730218980213683920445578950364319487083369096154293346056732116909292073806522679932576328617981584118709092903103324505841458286281156462799015505521602803470463525730322452919504065450704025566974403923932579303311459926094268383101826426564451055665880595738486274665170804579039059489744981450883895481072826914232514624072529090852059117911307530697441206890940742893302042246203146145158288958875557322801743303960251085192933008501060046975115403186886459386786616180900675026762279322322083794477295049939418852437637412324597435823255186965275806144271676687364107043438908062548023164180966884019649897952526998726480936755993942340825500153333428280103138737514531992841066268938957461894911058423479038753637257661511905947116552803759633710923914955836479940047403278524002037330604762030363463939295098596411926162344330984220578119240585693357383796462310873522168123561644210599484659973884226947045332479928074)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [26043881735236867899202532417646081,190101509330620783361702694437496827396,3070159005391055660314035695113,3109858921119466405711731142157,85080734083956028926662957472991424015,51628990708807206525939653737876365991676401470233306691710480,2080058390325826637983610346104371633106459,3464772800411629134804630749401109902513613522752824091283833645608476,277154422952923298767151708064971566623,4129922732009214710133048651344,422944692793815927972993075601320790705945825392272269745444531793,422944691886569590141248845651961547954486338802904517188797771346,422944691886548635860943707343924074661270693796121840324145229395,422944691886548635860765252366388871109473136785603402064250973780,232516303910834218596306134660426053597229592986918608710840560983807859011157,232516303910834218596306134662618573705735106521548237038829437501378403413590,232516303910834218596306134662618306053225947364224135959914985513291757825623,422944691886548635860765290493300088206107577221953215615514619480,3464762925778450685814989619404500649718289404997144222073839120461401,3464762915934606424975774299851003094755402395080187738157609072373338,3464762924974932623828186773190052136442839293842166925530532827541084,232516966653723163827031489702768808646640487165779606462031224672347107536477,3464762915934729027613660425932366920731926690319052021284845453749855,3464762915934729027613660247482849189521061434709993890346687074840160,28383337868228803398251122556396750102695028112241092800897557714548207203,45168492856313384031398010462060670731358158788184130470565372363985268325,232516303924375081624765219409233399905956577686242695971505775390877306236518,232516303910834218395438879130245012270441830285134327080736789762144358805096,15603942083074451850437814271777668031071325751333473183796766296427049816578698686057,232516303897354245262853417403536924339612468371897189338399137235978534432363,3464762923366940096920902130627658171101728687475765309460172808040045,28383337868221973298501945585153114796549694273229838621334967037031525998,28383337828729863898267085243274626850607670618596628441277691508617555567,232516304018682233591311444567898259069814415984849217510533788043479935266417,1904773556778589679343291446001958031551086707064309886217716891305231743113637490,232516303910895107286853609877043066671040866152126264958760252973712455675507,43843357557729595784210537336503481844487545895252485780578366133782064757,28383337892904541633800107563623354577926209123350113872026774316243660406,25962752094404409668349484321451671,2466273990020272877568820817562,25962752094399687247816815367073468,3464771154907071798632445337597090807986297250217585754747827429224138,15603904977130206653180243525648040193005312926380010967445822839990272751337621040843,1904773556778589679343291446001958031551222833304899801428009488877859070328876748,1548275169203782076216921575746089511193470828890680141444240477355956777037760905501674942157,43843357557729595784210537336503481844490547959288219592808599409853902542,45058064914764735010799054368264238324122267696562783013654614142733954767,43732929616180946763611581242707049437251654773906068795063409491764489936,42959934025340403619418888586132022586577130569022985500885206778698968785,43401645791534999701814712961317752215534001543241890240415608329022123730,45058064914764735010799054368264238324122835792215496193278891258882731731,1904773556778589679343291446001958031551222833304899801425591194354616063790034644,1904773556778589679343291446001958031551288176825648512615953763702769466074902229,1904773556778589679343291446001958031863536721228468461196813520902244810911297238,1499405701864064033469860672994997311150590669784634908251501560197468825935385535200533327575,100622111677499081751920271184733600975389204571465643504591623995880239636839659662542173817231290072,1904773556778589679343291446001958031372795086333687613823003449129253411773263577,15603904977130206653180243525648040197025959081187907305942082430556661421697531817690,1279386420327629912829486744876051593885604209410421679662322124879604552451415802477328281307,1904773556778589679343291446004953014539911881660683860796876043151871086907272924,3023906820313061584691745120247272820025094153045037160707821598105886563339513565,1904773556778589679343291446001958030659056899123815127299601473657344157578211038,85080895838114635157125880259350736609,3464771154907071798632445337460976531908746857407936450503980792688355,208713946784002256839533280177427558117,212686865177167964631703074364573134566,696982701302033042912011419088137592024810,10385851615279612499709192360079092,3464762919952196737904404627588917691809413712724676209319829461446498,1904778086202196182775580189048527060583619665073024746161632165516975986766163817,3464762922563471059825263736125291744210284528971648605500132180275051,3464762915934606424968099319827062881051032580865074804844761533296493,208709404108663928417818742109026299760,12750720895822135836371502730275260273947894147521789277436319545983718677870396857608855572361078,81853548219260145256763629855799664819027022163832,40530519311270125166241854522610509627314340210819009433467998251921616761,33059411797997385592698,270826244899466171747708796,28383337846830413955240565744524538390461042658447767870878652008802201476,1904773562520977444548113790648025044813287128722808324186079656070253069206466456,28383337897850897923878468598447496100483745235768364836867055478591369148,3464762915934606424968100434907880945282885660408309172487162638020546,28383405301005160171791283138368912066219408129371184774667441530834169798,15603927260782073153551559067782452335245017339042223135424404676217993926598724595660,3464762925777347163309387543940604632683462053548752059652012761853902,19797771156020980372297468034068432,1904773560754561784992540173400395340989950856942600321799004354574143130610610131,127827493537132505504605414892000843773260592063166793321821189156121839566835164088545242,8578349731100095448625304218300543259469507605394369030602522660101268491790730669950852968394751]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 157009559742449093102557856491369742705355434239073753797640712815651650812404178392306226389868498193885703494247520940160415885105244106946149275921271205269987334958914138126898798460113994413619212235154222254832348937703169148082770473280826418339550211158600066454670391824915558647603212877437497692577113338611852862703673802285212348660346852847327528756684017978213781035363502981061949801575890180801905509237524609183585874761630449596854127433858621002450402581136968831443313491473552787243993034532766698097014752516901529700183024330868566771428569829334073920737281571284258896620249260034060728329830927626211747347343222863376343653062653911504923728861349987846815340110578204814329842617292148326654587632146612679233523312222243735097483821533478344053274484284116213905418996746770168803332825678702253140451516896991385266637627060072629052837175512503545725675421807335930157286393473880026445755961183615490418283182538681622216328671682424029949664370447052401470260209984568089216013931530813639586879673103884113183030585386188867877782205607622676237562055488882811760655640094521661803060665540782873381414927296861219996755322869312977579939252948601926743456863964241298502096720203772521536887997911662104417543111589396497272942851981499903215987537344809973582635852260813447741040745808722037116072394695228272707928954837285661662619922190893367275282523067437381901230250543957389113506442788508271675404482580608571964868087485478355712811794529696142561042730057887845678387162599844045656526544197359564136600027823500120512627299477602383691844979645659995383324202513045890811250052593185141084723618140707164645513756535345952538473593916930609282653276808703434728447285255661856762688132347296324283264741042953099202027139277053133539159794920289408478057338221102925507774222231539955109092884567040761885908971726237189779429814985958218880565738605066314446011831413967690567478922772926786376953895921909786453913349756896346297119269375342291993660664977629939234802235877728462503635214450251229487086786472173356717644448523037357755285432621306782929395500775083058233692483967879208208390649500703745008747194177146393971873752897227753821452487743640932760440043887857409996941962934321859279624547229039570642609069922082313332785419149419633270475777414029042754179339973011093978975912801239932105614610622719371343028243805035857121197657005269437667660350670902237404821853723251003153296010212303514145357114775697753611511900404816912028692569939010471341908581583999899854716546035966932109175211565959226401753251015696347187743945446929849504752470943480686692983234452420137243170854826975004218150318460643141901100751725037757418793958382479508590693174992112827817526549855358913241847235939880726969462988642042958934632671482267622208419042270401402696685524847703338366679340170889951178375813353412943399557719066536488151856571508901171803926124235319059146728342026867730633043289109098188025676424685226764419096513212688636169063358176202986952152615221497627483724797567245778326042790322065344952509438800957246438283485490219958192796056099799463184936183282379176794417720346388911645518367185983840474072663586866314579991589964498644743677556335199340)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36749175161640532422804,3464762925777347148343245134653883642180700746897215595840011466879177,3070215825937757376390993588427,31879811257309774590159,302267762221753456221335760,276876482852898336198144209,301058836402119036642308307,232516303317698935466710381592036026404051031396128881573315092132564225142996,3109856504005696967994166816981,1862087913304042560185091043543,85080896155033330433595143931388801240,10385237513598046985390305850470617,422944691886548635860363686502327011540016566006332848316112351450,1904778086312799298149147249972859867074125553887495497125301035002234062240657627,2816306982947405477354487037148141867606942832959381876316160611911399185769738466,23041411559657356126795984940708067,2773053392567967126222205530340,3023906820313061584691745120247272820025105044739478219197654591889912050551271656,213351479175094277214083173126054523116,10385237513598046967382504410755310,85080734004695224087031339010191208705,696982698705854903083654755735874267033939,10385851581424967075930314766201212,3070244839714706269717056500093,2080014540567569833150925644613477519569278,10385831735697826784416850179436964,3464762915934606424970292821228240845959136442492893504261187362009551,3070159005391055660314035794384,3783299521305122719464814522836,15603942082163531679713294266219894434072176457478883189997863724959911243713600205302,3464762923568346829798334099077440783089949928064062306220389813891577,270826244305052593585828346,3464762923366940081954759275326031880758508765193990488873881113113084,12750720922180753455731839102244382480477449259958070906914366801978250058939000511898354837271039]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 25126069499056222438778281689906791634011359853280922269129158094721785950981029218431918037350531752064765388923375061137470075597235403307733986884747629848906743536873865475067147078187896149187674540947886680296770276161615186825778087690623176225180066776903363253826928767949261947405177641585213598167931532069784123520315289274569531816697151649739128439407176516369832056736820027150588915166450722063318528938768030064671451897037946421770436450642795747057367402651489162940659118574355385724743039840193590239069162216017076925144413132692216083342121869970500417000080168457694825915558338990254298955034014628450716623178603906028451836862896562262362186957583507949001807571711496939505125049172917633035420704943111842322202408616599871595025002027364077957318896203893684787049805596102849230505382555158119577454802989026453784883760824653834979568925541765875387305052381149200437334330015770092707673114116809639044588293717170634257235110436489678436200628753698236251247836462838182809365661262359566289807373625456030467846316370399462890564755917632931922839095995750605369759416744945064990657283268762417367580055017088924128401457515751794808999414029554117112103744270271472072962115510097226318383298320017903612235043734444006006481561708712849736396252872992263669659496763450460920638395807312532837699851244569696691615227159638337864538417840670867818851103711915089396917829401314455352328172868775758130677418814006128279008479456209745543139760496079750602801135486783907013605159584254497830048775561824136060686483321097175091056280607595626912642527683910777732002340266349868957842902186816028755775706247999278912006812686830397591318986100767906373233569026062617951611413467915269003390921411876632245210770810368356094140830128840495912032901090431572212760624608229391471756170808661378378515611892144588715221317443440186713187336045812322511152434532487539448239553832762846111835367969264525002656326543432106913876719708229119936759515509801679823476298182066208044923532076546305220555613335839373854722727456710930865150174849723928392911918286754180556247989525959024129187584793092348228338173199432479922294253136755423507601523001555722423852025005270790518430084257628982485637383161161476173591866571402051924074630747111518233472176565005880082772894400783056818919942319569923352256452649744486077957021363993445297648493981631981132021264954927296308596411177250274763958873337586545632552709722222368319627469603740806812898683395820025364016380077139915649222951366198818162103971080062214364638378442160881944214052798142645795562983133644809214521999809907524574604690290034747209685941406753302139596451241196401727722783705383324864083209147494440301617086393672319418902192309878217246782763631198066470398664045717425836181842160159956886910315234162880050252221161745953848447293509161079950706012744079256908996316546612536729241266844224946604977145466552813968403542313300)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2931576218994883743416842465797,3464762924371913943615066066750113469394854998724705899437005374140935,2416730997464690779610332049929,422944691886548635860765252375028853082075089959478147956073214475,232516856225781613972660187088463559141959329608692276238352031857868274414107,213351479175094277213506707967919960604,3109815400085126236027799712294,232516966653775820776212187780052735941124113869913618860441578390512269537894,422944691886548635860363817171420523524902204878540482616195035802,35892545766226866301085698583160348523267194981520509668398781973528490651,15603912439394429759429184527112212271004024097675572194928928697086116066852925780651,406213244093423620266144428,3464762924171316437229438211283331041740453501855223665853159063859888,28383337807336295833365620450260095326784101774436633868936836497185616562,2297547566771671016139115052953960127835280546795595439883281773674860050086015669,10714357137377793786161110913136912711659261171819907624742836083611262204305757047642658578313921,28383337892904541633800107563623311015137103264302211195557987748510872258,18256308061204515852244760405062343,15416493386689754228425211498803913,422944691886563602003620554004642266291459661416558251898469003985,28383337868226191608941853373827458418319425815819505854620268332428735192,422944693063535143165389465653119595489830163964556370834833191702,28383337868221973151373387618095449278965844988620198161681438333530452857,8296868221127210221305996252956485734039827324,15603904977130206653180243525648040194468063541568272028330138290645901927584476083069,3464762915934606424975042701587675246839013513758575555277910243718015,422945697620492162918999674983029361805266950367179742493161731033,28383337868221973298501945585152995015162696109213325704117440464200578013,28383337868229004437170100749986774497503286970700260222564605047000183775,26861594224124881777633,8578337498437474387383189647806642832467306818710948627482129501071182989764454142900179982660601,25151356629110853625134670737814522,28383337840248395676912882709208413732632351135144267727249848125130454011,3464762915934606424968831319623574391728221599593905007733050497217532,3763492480381408793662777603070,3464762920153063993436778590437638498734438388309084221128716827145215]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 180059694910508271455099120513304304637660223263657929814708558676419761137471157606852121716750120577272647060591916246028491189536072980032599321502700728378630930809045261381230555553306426210662712211999865908224275412759947016631203714768963026447610187656525377259168899840554290162064047253080291296320553527892835165489660030479582903887009670080003265802208368943126442766285735679512049257219263698873368137026987253516711374437265238477171348154950848650684591683372859859400160147978498855374452118968291232574897559530270562274445464404939780528244365301687397266818430182097336304606714608261811066096334628873903236031724070436230750745888128968247422016814761006867821472621915759266987816439589296346529522820151933696414871486669718094756847741518857798034364388250377675295144618590669933390506336952169098760770051203361855554254729155813772956681897230267880561567292412971800406400654064091727617483504081178889970448374716413973639854037998601900493288428135953369583278432739842867291188386606754665370579658756908657345462199611979859834774317600047623088440430994220139925220425942691174951779653403754974151117884710321018945113710863335780520098261421228809485316388384273243778916552237338805105949768099665754570673268456789042397809745611668011605591609537725664692476301332693753595267065543871608213097637751302492038939693643443823592428043731028822138077134463696759356826007906134667873971833906770481018067012968596914403014444962538643144048473181470681186400835934099332983924436621414449953471712581658227317289876560215444759291701099357281203806843736016752826513341223210134675287876530911473709628387114231226212803287412974548971777872777598842292388462687429309927420234025852030330247325691148144097338176763934064773190475827944427671991152729685630625182001838712872987203158894450744063861880301177634745731694610136783665074992600783249494728080368907950357665005726954526299465684080254975752088379440369819950634291456424880309693292246997258695165995955012813734579508167077482751674413199244115671079419452463398665975977770829870872317500071180381424885836704369289293386633318894544487737879581742625939168970773092496872059874115854481753939681288163086526090970882083741987710925557418147471543985490526846648654067753113792698668296851428924840832732726068733943789265028451112698220382440757610050074302327852530536773337277168019752152476761624901083133651943403261019107665161785179917894437377635775383360616685666557984724352311572981556443748370882412486060364585435348786634897762072362181938692368846717082880366019868283169631837147662931577250607146078127332491644462898366663600033908719952935314739100403522325145134449569663422989430548128264960550486944449232576683235520157028619022089654780038989604683557956290010724144783366616096750107197227258376628115341167083937922984841961845799619790850361044911485632415213205341175379332800911183091742143911086300060883669941360992457886269360102)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [25476509113255237986127862142252036,3070196483124643542324197962757,422945898487747695292784117728290823271426578057900141523898381318,8564509849893042432369527083070680216254624838,422944691886548635860453041930286128957530009407605951695653090561,1499386305771754410146478879224264435279174773662520874741557189450670997503581075852627162370,310731423965038532850398467,3464762924171316371376366640871219948594719367112780165902651976758532,422944692695736213357576139647116308973755959896058981510768669957,25679903520584933618950,1206053125179588413723822700093313980087736385846632633086229372352458360754913016337125684487,379621155274132930663101704,1904773562521570642368451401852001997438500591942321110631808204445116360584770830,422944691886560608848267300298850191759111472713079637199792551306,379620269830417386161747340,3464762915934606424968099319816170521996382242907473111683061722822082,422944691886548635860363686500997377697966753405658526219225707972,51628990708807206525923301574828781457270298914922081079440837,3464762915934606424968099319816170518101704026190234612059674533213647,5248152032186834044272740884392030234994761014320721497741668697190699307235672301199630514082414163242071509,1121984830439071952737673916940774846524894126358300725325624325020748682127501398736257224432250739237389071505541091149488214600801717707781604,212577753876438901660483145088359392496960512485193714369272238962741794664251783814890174714819552253409506830843909118795888107,395290008055062907415822499486978613463777851392739236850362384709501335412738007796199932351524566699972871035205119]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 58149836839902537471131081420631902283379549433305181223062799788386927299583733176595454105365022651667320886676568900643750189506620500725500397404098514661498563503294394491810112042756262782194267334546843564659361556613484412968207601494942069898927594563320292905498572444961959831073797474720110112482439243319366281751128670012415160020932867368739553154256366274313100359871323593140088739414753204532812757303896478516159158113042395899815472165676904017865329457065857639136856728073183174227508131079901400734833746318264132346909123140242372673981655772032043108626021030612191952917380909139165894619696449461704726491361914198129470468209873509721093025697851653761482163925003345976233922770958661416213523883304630230852535255915107426434443665686395819119473663452728910483416584254052981065116345376269927200884218317271672619096577247944935110431095901509712008798850515475830275959369794270907463971079302761422786752128306468795772012033406845081474315677214843487790933144770121176264529219720167225455396587348072873408221995060445245795098839677250922821797506747416322973411901264509906335316798485086907869636596048380122926558791785337769854659487277182440973741330526590275675071974839972656918756179769193900962432963876280320712022471414192948693364850116641675846796450265732306179836397381367672862311177112761807190277244991449211354761773283501142145691287903595536748143117825966244249928881330441848124005695291263959032397178727741490004799034477024271436803666087301195476754577932834082096885814722930647349570898891038401105447048678456267807732499536709948976464016689566289613966559596172021698226464967972506800966021863378042800232048688836402613979371071164337571649344002216556490481041265925349708154932707657547101851228184289692704030649381454042308501249410489977287892411009025277088890255082108751220273909199141415101013554020440971736947067314265886349875866027182386601295325390620262585946136586469231690699723820424323187437324744297621656003537289582663130286684266708738076277059610902714970423566747669720082627963749945128641628906609566723354654361444008631590191386840608995012036191453599850651434755418442886341322637256712538297002726049327513593791959666006670605465221589091503366059574528668843872256891518098900262030663316918990310711411650209029027665313403662930506861805123263443755805269210810612253623271691197218347642848985845543818307821700645112949225248493709841107377062067157683738478808869318877604348341783735073320395581865880949082139303150370575543777921981300061494509736107589736076671824948109645437778732575268203933908995884423890472055457646962741647945435072176603962909225592581558243530464220899084303146953210622518909193648321927476945035442393109909454300469344320133269785134222510629054497896477323349875110398827391902309825205666132884435260231039779863688727810129087123165283038)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2931567749578026538715784066722,26043881732821378235887833511900868,15603904977130206653180243525648040197025959015837740092664092815806742836835865507552,422944692695736213357576139647116308973699139054335491835450799979,422944692695736214819122514599972492178540588417400784837300631432,422944692695736213357576139659744218372155177486662363979809994681,422944692695736213357576139647116308973699139054155341250064824295,2297547566771671016139115052953960127701437933405449961047836334054321038876620799]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 16429393303960845492340595050574735818425708774255420332840053767568274129830188937058579138198412950347285237062326851808847484092102901241529632943010899899614900153132228902398391053308819708702413238667067612602053339767736077144455530327183581566062202275645307628821552149998900313456657266842725733823142353411272977177581381703410800760509083442131788679468488821114147433579760613232420683973722709270424931662337244231909038326581605032045269630657659173618802107599244709892612545818393756185272555855621885380808688406117226275471946512722029426155288106658463523294472258015369100439057103818161969122691746663597781527985497542884573103800112267925971495971336027170566352789874347282803780124470650193706513247479468342133227656421324646288303889312616534066397049565419674684217638809619723143328900598115219409964015199563682532106588603002869313311906269910907384286568794442542415638049563866811890789077890485035043448016199904537920216550699348889542363968468495489187274682486326282384147088754102961499482501999596254236326314179211746596126525439256478056002464848570845853134085540142921093947357120974586777525723947276310724735506481804744156120688515641909130542031671354554674462294360774515546663849146630070293439295997019510021590663958797469103426272230681156749135305491874221697047368643006961535206853034542396200038368588986367193106521822076414775365171699436144160980981098271800688665788794101776088885714861798872398607171057928212583720365808645733094456685102849371006353916917707815744747275838235319766805773836012500242483688921724733507695846431772297201175575537137626864653911668710349964440195322006980578478518409807835970134781800469543402074140353488148816992617250889632687526029188749051985908919287697611874982233757791172706729834819465581629317456882663344538918120911853467749491761968362983902093816540312890257990148864579570641680600139786739293532389381933726594342325256762559229959970429475031259711059713818553349648558703620871195787686318969434875803487488147258957924559689189382058182467026049518491187017595327701231740964786926804680100439686641464708822763369799848913322774978373431192722225690655978247662953382094981405828753847272676039288674888463422654306243067605695384392495282769893030316933829510377848870956601233077299125095537908754612331802734938450927085628645692561290485579232986366382061662230311184167264434340366313291076787673351140996972617808462063691501161748306520801026157501730785854731271911818093855736141521999565531189985716727527093044531586192388325238601130919475003490870550053981163306050012045430541928502908189103453588959762324252208710215450746729929651550825221282471266335888525002699338718706668884804651145312338264090305826604237360832168397396937)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6302367029883692202871496774271091486483190785512949332204]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 237 s20 14336 (Replay.Compact.unpack 237 14336 6877585193917843458788706247519781295596293751626978497132573599778739896840907636915398655139431675544642111222074094731507177264301670148052938841236213479701604293176033597241917334931169684752058847384169193936833799800774212392538906995120316611811454830775262362128073759170907317379987237409627105249899927923671366832465197407402211505484597995348999822743989411253423430288159772130721261116736512959303974980905631595320860540352223172394972104188330280429532381284557534958674576415986645650720821192066244507018662183407999842249662246304375035654757640584914205612099247397911431588333458334477158949168060245453662866360089859083228100057624998506576546678886037667913713333246225771054631327846781132894452181804687513984516815631543041219738743618907589915729611517238543309164602889992944950485298688681034784478627409534721149128989940209306953585176616673761537269313910747305992223392645705915872246616569223980507964730098551372347964664120917761923886555749432577861589848550553778314324770465469290219171976207721321430725100728886300849164263137701188592243543959003450706977084697886698318704655536856953109170159250445135176734313745521918016580185182346860983114675435017843203941199907621460590696648615775983717825236294453441546890547215708579260398571872261830546441642403623392277)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630174915046479409936346908915021584246028431764767935299584 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14572
  rw [show get s21 14572 = 232488804171798923630174915046479409936346908915021584246028431764767935299584 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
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
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have bit12 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h12.mp (eq.mp u))
  have bit13 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (232488804171798923630174915046479409936346908915021584246028431764767935299584 : Nat).testBit i → i=29 ∨ i=41 ∨ i=44 ∨ i=56 ∨ i=65 ∨ i=120 ∨ i=125 ∨ i=128 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630174915046479409936346908915021584246028431764767935299584 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630174915046479409936346908915021584246028431764767935299584 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630174915046479409936346908915021584246028431764767935299584 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=44 ∨ i.val=56 ∨ i.val=65 ∨ i.val=120 ∨ i.val=125 ∨ i.val=128 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
