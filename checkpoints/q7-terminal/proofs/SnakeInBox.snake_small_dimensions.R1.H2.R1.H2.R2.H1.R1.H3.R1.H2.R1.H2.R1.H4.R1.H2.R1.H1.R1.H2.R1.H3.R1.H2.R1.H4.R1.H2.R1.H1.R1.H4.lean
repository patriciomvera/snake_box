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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40134926082057) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 7379454313395251101828)) (.fork (leaf 7379454317793297612932) (leaf 41232558546947))) (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059465) (leaf 97317584773263)))))) (.fork (.fork (.fork (.fork (leaf 114909770817679) (leaf 97316510998665)) (.fork (leaf 114910844559497) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 15944596496403) (leaf 46731190509587)) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 118207768879251)) (.fork (leaf 118208171548823) (leaf 118208171532435))) (.fork (.fork (leaf 7896026202252887867526) (leaf 7896026205551489900678)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 13745439023113)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462601)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651)))))) (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 102815008776339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))))) (.fork (.fork (.fork (leaf 51129505521677) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52228882915351) (.fork (leaf 52228882882575) (leaf 86441664369572614550798358)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 105014166282391))) (.fork (.fork (leaf 122606352326799) (leaf 122608365609119)) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 122608365592727) (leaf 122608365592719))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))))) (.fork (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 35736342749213) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 24741763391523) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 125906229469349) (leaf 99517413499013)) (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 1368103)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239321546787) (leaf 56627600613411)) (.fork (leaf 30239724216359) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (leaf 96218610196643)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005338427555)) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342))) (.fork (.fork (leaf 8486322024707362447494) (leaf 1384489)) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 92919941079177) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 32438747504683))))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102816082649251)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 24741897609229)))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130304812884133)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 26941189349415)) (.fork (leaf 61026184060971) (leaf 61026184060967))) (.fork (.fork (leaf 61026049810471) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 97318524510375) (leaf 105015240155307))))) (.fork (.fork (.fork (leaf 131403519221931) (leaf 96218744414351)) (.fork (leaf 131404458746027) (leaf 131403384971407))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 35737416622121)))) (.fork (.fork (.fork (leaf 26941189333009) (leaf 62126769446959)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 35737416572945)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 8855301943827497320616))))) (.fork (.fork (.fork (leaf 8855301943827363070096) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133603213615283) (leaf 133602810945699)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 103915996995749))) (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))))) (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (leaf 105016045559963))) (.fork (.fork (leaf 103916399583387) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 68723839311931)))) (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (.fork (leaf 103916399665325) (leaf 139100906021045)))))) (.fork (.fork (.fork (.fork (leaf 9298023808194401632412) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 34638576148527))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 34638307647519)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (.fork (leaf 6912811079) (leaf 6912925767)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 51132458688581) (leaf 59929625469003)))) (.fork (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))))) (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62127843418185) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))))) (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530437) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 121510599237829) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495)))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 103972048137830297584173128)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (.fork (leaf 1794139) (leaf 52233044189259)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 138003542139083)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (.fork (leaf 139103053766869) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 122610245099679)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929469984315408416) (leaf 141302345490653))) (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345490593) (.fork (leaf 141302345474265) (leaf 141302345474209))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 141302345441441)) (.fork (leaf 8302034753247350751392) (leaf 1859683))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606166782115)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 125909316706469) (leaf 128108474179749)) (.fork (leaf 134706081079461) (.fork (leaf 130307497435301) (leaf 9003074085041039229124)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 57731139051561))) (.fork (.fork (leaf 62129453998121) (leaf 108807751488355205487820872)) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 8855486620552901755048) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104127639781) (leaf 132507057823949))) (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))) (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 131407411994799)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (.fork (leaf 141303419314385) (leaf 141303419314353)) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))))) (.fork (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956299961)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956283625) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 141303956054201))) (.fork (.fork (leaf 136904835801273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 139105067229403)))))) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))) (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 114852675792889672658419772))))) (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 141304358985967))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141303956250849) (.fork (leaf 9482770506746634698944) (leaf 3195139)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3490053)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3490067)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3522841) (leaf 3391773)))) (.fork (.fork (.fork (leaf 3440925) (leaf 3473693)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3211559)) (.fork (leaf 3227943) (.fork (leaf 3375401) (leaf 3408169)))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3244331)) (.fork (leaf 3309867) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3408175))))) (.fork (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3359031) (leaf 3408183))) (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (.fork (leaf 3490121) (leaf 3195211)))))) (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3539285))))) (.fork (.fork (.fork (leaf 3211609) (leaf 3359067)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3277151) (leaf 3293535)) (.fork (leaf 3318163) (.fork (leaf 3342687) (leaf 3375457)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3211625)) (.fork (leaf 3309929) (leaf 3457387)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391))) (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))) (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1105931)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10201653272)) (.fork (leaf 10604306462) (leaf 11678048302))) (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12483354682) (leaf 1695751)))) (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 17046683655)))))) (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10201686040) (leaf 10604339230))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12483387450) (leaf 1695755))))) (.fork (.fork (.fork (leaf 1695883) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 17046683659) (leaf 17046790270)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 95667175669776) (leaf 100065222246416))) (.fork (.fork (leaf 102264245534736) (leaf 13892714512)) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (.fork (leaf 13892780056) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 139648178307096))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 102265185058846) (.fork (leaf 13892829214) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 139648580960286))) (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 139649654702126) (leaf 102266795671606))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646)))) (.fork (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 139650191573046) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 139650460008506)))))) (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 139653010145376)) (.fork (leaf 131956697071716) (.fork (leaf 139653278580836) (leaf 139654083887216)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 3, 39] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.upC 7 1 [5, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [12, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 37, 1] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [58, 63, 27] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 1 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 4 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 1 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 35 4 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 51 1 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81366276542475,46182978195468,81367350284301,151736094461966,81369497767951,151738241945616,310099059052561,327691245096978,362875617185811,327692318838804,362876690927637,433245435105302,362878838411287,433247582588952,433251877556249,59379265671196,59379802542109,332092513292318,340888606314527,464033908625440,340889143185441,464034445496354,393666775060515,464035519238180,85771840229413,94567933251622,367281180872743,376077273894952,499222576205865,376077810765866,393669996810283,499223113076780,393671070552109,499224186818606,23356280879,27651248176,27651706929,55572729907,57720213556,62015180853,53959954486,57720410167,62015377464,62015639609,57718050874,62013018171,178140481753149,195732667797566,230917039886399,160547220000832,230917037920321,459649822396482,477242008440899,512426380529732,442056560644165,512428528144454,459649820430407,512430675628104,512426378563657,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,63089512528,63086891089,34536232497912903700563,178141555494996,204530908565589,204529834561622,239718501879895,204529832726616,459650896138329,459650894303322,486039175204955,521223547293788,450852653797469,521227842523230,486039173369951,521223545458784,21745864802,25503961188,29798928486,21206896744,56109797482,59867893868,64162861166,55570829424,32174977212080062009457,208931102888050,195736424386675,208930563919988,477245766996085,490440443531382,543217001664631,477245765030008,490439906529401,472846644777082,543216462696571,208932176760956,204533591281789,208931637792894,490441517404287,486042933760128,552014168559745,486042931925122,490440980271235,490440978436228,481642737930373,552013629591686,34536448719079703908487,244119770468488,230925091967113,244119231500426,512434434576523,525629111111820,512434432610445,525628574109838,543222907768975,525628572143760,244120844341393,239722258862226,244120305373331,525630184984724,521231599505557,525629647851670,525629646016663,516831405510808,31947657369,33021399194,31410196635,31409672348,31408623773,33021464734,31945494687,33020809376,33020285089,33019236514,26576785571,66311590052,67385331877,65774129318,65773605031,65772556456,67385397417,66311000234,66310475947,66309427372,67384742061,67384217774,67383169199,60941766832,60940718257,56645750962,302267762492004626020765875,274909317206196,274909316681909,556419732115638,547622564827319,547622564303032,547622563254457,556418657849530,556418657325243,556418656276668,538822176313533,538822175264958,538817880297663,279307900653760,279307900129473,279307899080898,261711418069187,261707123101892,560817778692293,547623101763782,547623101239495,560817241297096,560817240772809,279309511921866,274910928015563,274910927491276,274910926442701,279308974526670,279308974002383,279308972953808,270508584964305,270504289997010,556420268134611,556420267086036,560818315170005,560818314645718,560818313597143,552017925607640,552013630640345,379611858025047785011482843,25962752060549764298613802255945949,25962752060549764190503218990452959,33945864616760112255202,33946116849130403926245,35421892403824187412712,374793864665728548109258988,295012731564574974149791982,27451673835331179581683,295005647204103767823323382,25962752021863695240977312612389111,311907879299243541086212345,23909610725211147211002,2416152828,4026765566,6174249215,10469216512,36780085506,38390698244,40538181894,44833149192,3490025738,4026896652,7248122126,11543089424,37853958418,38390829332,41612054806,45907022104,129757137703193,120959970414874,120959969890587,129756063437084,129756062912797,411265941475614,398071264547103,398071264022816,411265404080417,411265403556130,391704363136410020340699427,391706724319651455163306276,31289353326164871090469,33650536567599693697318,33650680682787769553191,394124871286943072905269544,33945864629959086248233,200133935993130,472847183614251,481643276636460,468448598135085,481643813507374,472846644646191,481642737668400,226526510551345,235322603573554,508035851194675,516831944216884,503637265715509,516832481087798,508035312226615,25962752060549764190503219527389497,2525699939344351588937154498874,25962752060549764262585005237047612,229719520423821942130184509,110874169662,86178107711,2476177510334501902959958921537,379619974628471217820340547,257527913381994995692802373,2079954478262363281442927644998,2079965361398734984301899256135,276870726549865660946780489,3109892780192054758674024436042,111947911500,110876397902,20203726429766389912307142815322452,295012141304800008190693717,114094936406,4209126706414113260082641113431,29856974723800339790458176694391128,28558900489821163078034899138744665,461828554846805744978694491,473913975381508598435877212,2476177510334555939557612818781,494455678061052546466845023,23041778044314926414897535674814817,3644784427818549221701916823906,2367220645020199975997378335075,2060145022143449308805405741412,2476152119350389026210031047014,2476177510334592010144664064359,116241895784,116243075436,301056917940763964056211822,5709682305685905030576451060872606052309700975,291385511383846930658562417,36750364204313750999411,461828554846805749273661813,295010370147117758516138359,278084965896596592349352313,2228553225847193157073919119739,33650536567599694778748,31288614639056880046462,3268312835528038054057002471808,291386101679666085457367426,20203726420095426365493659035701638,84567363976,102284235146,110874038667,1709784646780773366659653855012440492937613,102284431758,3773395991840173693419877044623,696981374102783336584288512231770890441104,113021522321,110337495442,696979375635865440794415236090395668844948,478750269027835068952154517,484784271504135513069195671,102285480345,696981374102783342633197795423551758406043,301058098658518453699350941,696981373615926277934134157719443315626398,2198811231504886504404969623967,113022505376,27747218134252147839394,98526663076,36750364151517326021029,67797605706495997883648211980384342441,301058836672367999631790506,3070244840157428127491185906091,24015492190628864552925920927945132,105505788333,102823268782,111948763567,301056475002715806500065713,102286004659,3773395998924588214412358717876,37192671763905632932278,83493163448,111950074297,3783299521305122734857978089914,3525801946881099906468214346171,193449531919818659144962492,114095002045,1881880445346907620353327534526,2466266734841771506305476989376,1733320387077744279796490441154,297430878405763610013012419,3169281252668854067275066937796,1822452069906183584195434549701,1733320387077744297390018793926,696981374102783336584288512231770889916872,302266581756288516842918345,25962752060549764298607202233389515,24339961175909654795021939850645965,25475914766626949163754738743677393,25151356598886822673028004585443794,24501695551654658545891650421952979,30830530399284500837764638853992916,25151356598886822673028006196384213,308312391481982579375968726,36749643318274314441182,99062551007,86177976800,3080073407070967122474071757281,301058836456188620449812963,3773395991840173693417729036772,70456386216624323759461067773664432616,23041728506159402222755218484400617,111946928618,86177124843,115170382316,461828554846790351815905774,30830530399284500837729454481379823,479948568225676996370371057,4288379048182891887777912721906,479958604479581744309408244,400169500385016218778800629,70457359891139638563532955323616924152,110873776633,1227274815311988663725969030698027575494116288832803327]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 129246438939721922120269122361867312185705816464596111626229292472368677883214117117412382550848707639226816662213736310921761977114253548805973020408328259826319595414616302484596870923284467891430843544962573610133246369140904192603297664968192551150905110227214656890161020177028725272424453198964006245558296626155135225790934903221586875614135192649658928073257697403435453961904703572485466702203831310505327860239487814999875336063117673211642250018825529013298717714678133641986938525760128109796368319220011170250228063989599912822523187389996703314447613387603743189790833378926564534303642817477180432266074401326453546724153756816016084355982444833437615613031947547881741526551315175804375769306756861974264286460735509675216883240674469188782511073715427477225131665502945557882702437622751128676742393930175299944105598783370832566794232781318942682925246364137006188298145077200930245169224237697841483878648133894371603278326678222491173707638893678893456251657837489973966263029198231639100139628187328363450557087648005394766083874057430453378191552696884046751627995851057092103560761874088987909872823787596762295667647186200254181949527487522429260566244097489228291341833778534024896962622327515617870506849719712950483319980362246234146952982015720808357971978464947557822800882018293943813757609896977997629602889834388164734932111079655299245370768978477079546132110726135664999451760287075821493219963625140073204594461776249484246572674985191077528716122907215461516034182731518587086673639288920693076057437542509704469860890678795233582265205519863140432612968822896713142563776496222882499480632939864654771982477067198115129130037943595064299940544190173343938177372221948845888892616126986930903174545515460795255595989492246334211256908760808463173594109788650275171698679684064846761593961021554393590280560187611110608648083756906651570279360312170357398433225508158370697510577149902145124792072384104901322676418150271208920677304983803799835212624418678318336338169932012272358646800532210432076530215910229281095169043252182896817598825616920628079759185309467645612569021575292267340410985951115322125357846713301053596322371813120207623021703692492554769356328859136821313537245444880040326173710322598218159340761245102341253926104694429181831422654627355546042753104325132358483197959497889389706280009148854328535649597069317743001302478769495236312966783096818937461392004860166439796152692698420338909238884258101805073198072879336829547795772689421980136914453641859026601486177397707710300455980245293945961541666821880190127048980947287646085827736447440871338733581387236316191153659837116537076407867203924656935531079946932433002354095846847801605624505047930835558075134304707720081659902546978908067651271945117140604884551567215791900204131053484707597004642203108260905008222013520458814266964324770143158049914926759128089570141965857919292917051656703469011471865522756600797779919101470166770241683958298136066793455099246126997798467477336609696462307988348190038014846983162287821876231178660031378761443938319042526719577956223317087371112576743470147222222026376299852568461942686908168206372239604068858497040106768590965833877533815755934948078802328159504499661993505769460031890557888383837340810120005044671454925300295402042584777560411459127529194440984091200545207325832609673887221838341802601084213384906939697650932195717692594917318812719555931486960865696184085881896281860902248910487023281665690297560917028459163033432818764937309803972444065626589280534656502957214697696134199595041680498481099513264886249501517522311200678394602802038236413533160216999073608113912301033120270173927222601996051019651765091702294330314740540436426138307117614080045686421470222848889004172160783276749319523891573289032897592673715785206020831951986949502982106072875978563788035861463383240062853996883649931053340849694245657953585846275625565067078579268641760796963259438605182223951964285765739034739775606393488627040710820385031810662960186937342946573958993975089576197331476227518675316346784877697286628721506366845728393758796316258257207627642152896320230741466229148863303152000173288859014529644678626788963231464506609978868376484897315771868877385103368480996400510239297037675422265783939600424597245160169571901956415028227924779619423844665623372478852106242)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974723800339231959038557590021,696982703006230821012279327862065770959367,22717170333583424789525594194350604,25151445798269497118827035401425426,114097164819,115168154132,696981374102783355927101626065835537732117,195868859424670205243167254,27585315141253940271372237661835800,5442024322761155010366409076770922304057414174,116242879007,30830530399284500837764638585557548,3763492480676610742045980365357,3783299521305122776637540635186,3783299521305122741453168022067,102283252276,460609887939227939716796981,25475914764209097614608468057952824,85080734083956028483959120700346536506,3367345621852282965716307153467,25962752021863695313052498836361788,253892933046530587658666959617190629965,102821302862,696979375635865440794415236090395400507984,2080014525801965732134944946546010033033814,4288379048182891887775764714072,301058541308290038167605849,3763492480381408725488492253786,25962752021863695313034906650448482,22717170333585490824875045145940579,3763492480381300654490599133796,25962752096817538850997489246409318,111947453031,86177649256,113021063785,3763492480381408776077034001015,374776154674522877107835546,3070166259093691429063660081819,33588938105376699823949706722874140,127895220370994013727906730510039206600894300590981,257527470516024240295744439,93912587096755554420408208394210293144991495525304,3179141250915274771736566305721,2476177510334501825987165655994,114094019515,4080405121582948001594859852732,113020539837,110873252798,3793203032468739777818263032767,302259497341767517918794688,23041461111110916526566047675356097,2080014525801965717620751525415156205392835,461828554846790343225611204,2416716485041508486718147040197,37339633152170875229127,24583548243775866126092999677252558,3070233959825105641224507954127,696967412583903376551116235834102146798545,25151356598887265412911167240442834,29856974723800044570495402229896147,116241765332,23041728506159402222755220095013845,3080149569840360739476367479766,25962752021863695313052503131984855,388084079850297972158829528,28383337896205394494620662785655405111714703950369694779218422137755702235,34831632655246777521117,25475944477188039748974511996179422,696981373615926283982748220930853237167072,111949288417,3070233959382329738058779628514,3624823851101936661010415195107,297428516934256594264888293,696981374102783355927101626065837685216231,374784271350003903954097129,2377064926641210232688798045164,30830530401702795198825277953577965,489630011036498777707058159,9612955464063916838501131592525276676139279777032563299318,3783299521305122770042350179319,32470161148251430589433,696973397761173752458366480077895551161340,2069153403848387370242970064074004170413053,212686864563104973562392894458622284799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 306332573645065798393498986620076796807048082674172438505581385275550617883330615473860416960152479958294323392744598149803902067221329031597388763496053084200367388286103441677203747033591490017115055257435717148121621199189152311637103108224266775694516986011202236698232839930712884232253717581883771075862005410769178821752574426818375096871002008238330079771484750370764915646657199085473561614333767936344567699856917259097365600518522647424700818426463550215222538288514929340924584794156171841497220964296055570267460049127851426560665795810027480809239679074899652354384660027001057936635230031587585261138240457753207486246324055840730243483670545516294626921706811230719113666654705653968225718855335568620512886862808547553743097892873966865668590460448192225874118977291866974956803424058756431130126055576600385507250606915231392354528130574136360615818332301290958515333343227306529335807884499809570179982331550997334182441346068327564861185660064790194480395462309254685215550811137966237625222733678010611979820610689648130871355763243862342449555400494938524429542365584697656663531463589444800059979098712431062816080504901823417293782734177963369038678518147550205397903758684569223243696443747809513329455081991917604965792362851029424013977118886084325115197224634998533963892102361662340092082121002177255933795651326916292709824515669385072403916058000199169649080038158253858921489703205973281626551026471819515631836923811201804131533085759487259035310439252424828835195840124947950581179745168580433951663868906824438660758361304206622409860490374327938493213970903563895856037692294543923293535947083778597115868506097436438671795931770494100631288022059867012739809454908158280573938371251150538625861927364000714652042746946263616330043917834358219477806800827379209300871962706733535805710427925015475682708716338193764949871059534100225095336323753523670810253686068380004116253510931958784495147383768116544685721050427825678120217802615906984047055657609848633448797163969120191994069183364954465476507993118504095145871321235173221158302092505824008704241882121387280836288211935070587970278895305098029143229224913771086525151615247680972412150964070128606067756646044912060366836850874899140904540817344084307936905264564144094065023257009212143181431496612191890774900751523169240667808820478071694492072053307367719750120262692917518554072113972253596653811843231063185118128071402025493986648980135711393260121059656127565199024033800828863346294199601272282476870007771193226795709843447410249096777968107641901968787501074686407874695830768082521048078781784260402724018199499601564099545278872833172163814322248105365381578961476081724815606040270292427132649871902080792144411076019046556039818045627221197224808433976701101212021422829823214944374836942627133350567796992225494469359185268111422100620618322302710963211050327577434511904950714311914772026471602392593697345018894438401547405296069017206779305295805131194434791255360764131429500954226153588727635350286248047392467915580815434524737975792807581387571306314024215746564786166346460417756096377640280458791182371455051894994401094549936)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [29856974723800339718409370964759564,3783299521304906568672933286946,26043881735241000870702729293337643,696981374102783361978372380764608531010648,85080734054267234404707669726008054953,11330020059814439417996677084625201957172450541,51628990849485142039824421436315704692526967376694246583997744,23909826915584906827058,37487134778853996598582,295011108088938300936131895,127895220419994674564521869248765150071068923041080,33649779844097590302010,35420667275173707650364,26861378024972473799998,20284846164662158320711406885868865,23909718829193849738563,696982702356688631741398027796764844823876,37487062721259958670662,220050178208687569570338119,34684040540910610683209,33059484033738884519243,288967363785980987213878605,257528946796050265823352146,3773371812585659403318149387603,23041728536384761322409794609124692,23909772878986988361045,32321614270791040505175,30830530401702795198816477833499993,3763492480381300700669818606938,24339961183164980600127593654916443,25962752079892577412450068075025756,3793203037191682791817545258335,270826244341085788651361632,253900722036519262069841335454448719202,3773395996563116707419159270755,3763492480676610709047746139492,301058836672403184003356005,37486702611429177890151,3763492480381246595901639005544,459410703171527897864082794,295012731564574974148908398,25962752021863695313052498836493679,22717170333583424789525594193958256,85080896402675740690495679971961869682,4129922732009881286858633024884,680637185043761743939122031412482794526069,304684728561435151883965814,2416724952245188739340851320184,270826834600862953365214585,3773395998924588214418801169786,5709671416650001142840272022768066078206072188,11330079921597229591683006665955617631095428482,25962752094399687247816819125556620,374785156793719442012575118,3464771154908224375958940750370519897660518585020724429240330450081204,3783299521305122770040470345142,51628990822559898133627755641556447147204625757137381834528186,769333742247241100302883954369511212873045494541358531,28383405301008174087975368841165446585976449714848505584533719754260518359,468280382616925646485327670351186534471129,51628990834532885903290096935945197003492260695242509709645274,422945697620587958872167566454226468386421681820600702924646946267,422945697620587958872345972415814713371553967566781889816694789596,422945697620635855204718465950127339731736822340456215881429456349,422944693063586034845501353599320711321685778780745086303046899166,6302367049980142548459692709494727179227226330634539406815,51628990822558802810232047738532903483103581007231406316623328,422944693063630934002855709564174110284276425472205466085306045921,422944692671309085674659509031774815398527988153255909885920318946,422944693088177808362843318056991096197597454983213109736031294947,51628990831543750125553971712777054876435221575475287775155684,422945697620587958872346146641053056871623254704711801559277540837,422944692671267176383833805859583872371206627774347871024044742118,3464762926983629708073564804397280309464675298024897291165097402471911,422944692818410696837361017479653625702742737035098347121819948520,422944693063657874226930703159922497669768133709703555911741511145,422944693088177802880784924920905954342996135676285729619928061420,57122244125784239779837918285193862239268361051345511644638160021756964564907491284723222000978522852797184153087]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 123916072468992291874133869818003546291007557730894469161168456690054648512210749256448601022999971259766838754573089009475202840067711977903806135582489426888922453195176879002543750479906244699886258915926221455791335908452249844766732376825805141358818211736994771138406515360464503030892883893486196156083336617149283895498506004365594452209436129494122160368807053398794668034337022546144118992129490266160934204866051344825925573022910918454549391342021193023712694235991710764079800602158344218748163333026901599399104353856527681702796474947833544510181768962363110417767710713254939198013099720632959105164352410690240775925879135829473360070073244370675864552577783687972202935961142394457972435072246524262980446275478755338374321884735521629947475435176402644094050543881713105849170297983862841704495742024108273628414683265683748589065060950981439709741823926920085634635774183782428439783379575248047092039551935747341355606393300159034850999527727473537091296039313747456804733671526414106897414765894026271822754298422019568338888713799552131427911930720667207031794371523515628235951553204204570537458476680539412325454591722124787698667337854380792768544154638224322377197198271034747940990102804043594954596145428213770844706829278904668120520729692663170462191541562492342437982408881869024650253036755080739406651034292047982265034083113733684861650368735188188534700967776820317497373025700080444356229223107049584521764882077608330890826156660533655700738077115019277449267888544151070404373486181589909420420274387826707449726725757348563187117617882844337409510943213494510627145827054934561690682679196441646134218146193063753268496912032223732383982217788697098739653809689715530265050764151342811605255535625171585861592669086785045612555291170458029556120288974498227499486260733117839746313740375532754181272261812446215668109477548586337070260072704116786484785681894223690453795167401343594461659329242957400863251968113839672956961998821966449512586012392394350552437028230893886396364176943086117473806111048037050819960830127507904764440782534451849890348612265969934911159106518937540007255895242131044358466524372018770128220141712177515917171031256180185010037537984530309371232227994216327494253914190620096019147125879254988821496217085035900010204404666482333660520475384264452356598879316769124021432198615901432422738086809169379303455857411335762660591193346667481016015053727805967121804738037772681562428028333996417928079471360404543677182185095161719304741949911306711753606074182270152407777152320717592872348493781276966418096986130182991134436441458567670216152212739335303486986159358642264566808085341409823299698127028583125356429974283324790301934204523804656737951872804793307911170897855780873530853929560624802695073502514479386319141852126237991973317249003854181258232287556829024879032740731667161008486398254783088995045119244826857457502157891729786868687793142349930724011571301151330504290072769503357043110453023858977510696884078694151780642135648770578738199274247670281142901909677782948730823647216478213843584482258718727336769984548711618447739038785962009944979433590380)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [391706724409732243803739697,51628990822559899516279421077517757926656793308353547421521459,30830530399284500837729461193283124,3763492480381408751883483223605,3644650234838908650420291540556,244597424140239482157286199113505085005,3464771154908224265211096509067414857325563482514069872102613592217231,32174472690159508330128,30108185147923100735121,32173968282603196323474,32174472685761461819027,27451601799733551109780,34535655966782998517397,33945288098829449795222,26861594246142497986199,34535439789602838222488,27451890065298370401945,34535655962384952006298,31584104822205959607963,29517817271173190391452,31584104809011551475357,29517817253581004347038,30108185147923906336415,31584104822205691008672,33945288085635041662625,31436639013189729228450,406215605132538870822868643,442485446296811935570007716,360275538129070279925765797,442483380261475680100226726,336094069753274360757032615,336094070185633119124133544,355439244482743809409619625,423142632912737698656753322,423142632894712303955416747,423138205676134613663028908,422944693235285401817121831230552544822892707651857391385477813934,253902021312832249476519600,406213243949297436000261809,30830530401702795198816481860032178,3109856503562975099229216085683,10385831787687244639828752843970234,493257378863210619048629947,4090301392622498481251604567741,4209143638755366494641562392255,4248692427096181505826641581761,4248709354123799555275068380867,4248735956100614165207198209733,113023030982,475112864947218479671547592,475123491568991181428037322,106578024139,106578548428,106579531469,107654649550,484794307758040261008234192,484794898125908214825686738,108727867091,489619974782594029768021717,489630601404366731524511447,109799249624,109798987481,51628990834532885903290096937324400856540574284070922797094618,51628990834532885903290096936675363749223720830504610755942107,51628990834532885903290096935539548811419227286763564683925212,51628990834532885903290096937973437963857427737637234838247133,51628990834532885903290096936188585918736080740329876725077726,51628990834532885903290096936350845195565294103721454735365855,51628990834532885903290096938622475071174281191203546879399648,51628990834532885903290096935133870836248373650678167490172641,422944692916523337989521979911019699093540535616132112957316175588,422945697620617888598377041778389585725399477207019556554551498470,30255578934535570724584,34682797512225863112425,4863988760683452140,4863988756925355759,6302367026229893469943547767340566165903058353129899595506,6302367026229893382821957239609825108168832201175275050741,6302367026229893469934243171370071754792731703707937183480,32470161148247404025594,3464764572890044157948748884962599826827435219861588608177989011543806,295012731564541987458782975,35420883269812655396610,37487134778853997385476,37487135036140255418119,422944691641346353609108057093762253675475488571036100287286646539,166173459780896683451945461498086233868,170825595388028443832807280296320997137,51628990822558802810232047741210181550785601503192443486377749,167500983806671164854429396569808574232,295012731618624756815861529,3377255179268815967856897300251,285340734711818994744170268,422944692376947208937715828124025414710632727828068813929647609630,2060145022143449308805405611807,2436534410725430145565474789152,3819512132756707106,25962752096817538851023880478267171,2416735833167861145145346496292,2525695107773648276458404779813,2416739461273719756116578146086,4576066273292425000,2476144861072528324441068771114,422944693088189780984434738775287618528393376113660495908620375852,422944692916451490933424963808413999921186328170769736379933824813,30831778316589461103425851427264304,232516303883894016778615239336646723468522925766949373904216061806852797110065,2228560484715800079741590738738,256314706512447436019898164,28383337892914385330932400504745894763192993818562412223551717301635946296,422944693088189780984434738775286320454178742406753363284538070842,37192960029468036306748,167502525477800362327216208234809530175,28383337876455522838431672655200861351136403019575716536189315753943406401,302267467019820483630143299,302267467019816075650635589,3070244848421623515705372251975,208703562655783283247874723706804442957,287752387290192760381085518,28383337876451906345045808872179076965823964830636659668515979342904203087,2129510768264001333967905724240,2476109802223759500195002423121,308312391481982578569746258,264782796933714012697237332,303476393019605481078003541,166172485977601756558102564550025910104,308303831273901288814614361,34978161647371867461466,388084079814264776556418907,295012731564508993519982428,696981374102476294813105850433238800832351,85080896432356078487782381040131938146,1219719562930948037182160720064464384890725,85080896313483610685307660606423373670,411048357058066173695498088,270826835087190140470204266,232516304018739833683519145680226278680870986293497568576358477973195236218734,166173297343346817027320409715485775727,696981374102783355927101626065837685741424,308312391481967185406957425,166172485670591416561234960056685762420,1904773560533571082413842994064812398709851890627125368441364586684211267265009529,2228558066273847025726294824826,2069153403604909313644324564816465576990587,3763492480676610673863373526909,28883389355890008650011861386041215,443691420259010822885676928,83086161804701564202666733377900812168,24339961177118137820708011818653578,3763492480381300674281539540877,3109856503120181183861853427598,29856974723800044570495395517994895,305890702469599640033040272,3109852882245806566348700850065,3109858921414632362678089488274,422945697620605914515283983729192497950432746954058328607179052947,4040787420632753455921579235221,31878856388623303710617,295011108088942715088803738,37045314008291889780636,295012731672674566862411678,2416724951802412882353000191903,2297893588806168727225953851296,28383337850123833427906508909008675617595362068640512150924830242394511265,3464762914930270147308424032867987719818807859049423790299444274960292,36455018197933184128934,256315592694814884812986279,232516303910900047216176250687054267933942787123842892157253226898663234508713,27451889966313866500011,34831632655242214119341,25962752096817538851017280992876463,422944692524132632471757416079312283011201137854510110207256729520,35126023839124121130931,297428959638095568348846006,25962752021863400093072131648690103,20447154954256206821151155791468474,295010370201167567220512699,34978918342278345529277,696979375635865440794415236090394057906111,23041728512206245164304390127392705,25962752060549764262578405214033859,3109856503562993133419739551684,3783299521305176813237878626245,28042438110221288937415,1361287663909043520254777381361671472125897,4120019202840044132796371834826,227305653569584767202826188,25680714168521618855886,168822178809387606603971444087015479248,31879811277092125317074,33208084954392925542356,2476146074573644942872926820309,3763492480381156550297638574038,37192905966481298560984,3783299521305176784648696469465,22067737067318784428360186361944026,2416720116099134423836301367259,2436561009897618968197820127197,290175255524937218701301726,3464772800814761374598502263429266508566980275417696007207253934249951,35421856179289668884449,297427631472515661773641698,2287990063768852693607158781924,29856974723800044570495395517994981,301058541308287839143499751,28883300220580402643788181124978664,307098446706524521676904427,307090477604956506113710061,25962752021863400093087530717976558,34093618750726335109104,3892234614885201898028365322226,4143813095423580147,273244834714925284021344244,23041728512206245164304391738005493,422944692671309085674525704560583631659678773843620019716884436982,2080011867345974132072969990744461946951672,388084079850297963568535545,10142373488557809100456557798529019,85080734004727866412416634278225385469,696981372966780223431342817348940668377087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 129573852022862373228000331159111642813168520838517925162051269305443682683410097515849683674997858878651089546515845097254182543745238864490217492246059031396610211588647686905538856241927645958951291526951351437540540330771252515652875790365273125678970538776160836645102222743197529526441363094386032405563392737160879170975457531549789440527790962725978951963217155699961307343820374778588582467992480528799954040405796327947063352788390320521110604626453398830065430373341472490681905322961503506836330130035072193933744251324688714532152464594506821959491726937520805419346580458499994192164545186971776618271130693025171724815693020752137257114149437958464656377644139773299263616841885323368924306156773154803718262287522272895323497965093901868995942467581031286895553314969460586645587208251456576040259649330453422174876556032286878345264869188699210457974559498912283954572408301488669651945548335408048652313154119355141748134983444086471897099839654593928802956491224710369520193098786909332034835614864178990325462809704580774600837062689422080615876287678708475488135893945865758861940998611756423109761098067138285928890340034274435070026899152371655238711019520355714421486259204659761227136836932709476150280078402807713044182351743396864078497793094479209283348129248644144109678640603745804090065776572070236902438519399275950038491067016865110876512732031120562078371007650135792797039350446917026590651612655225803690221585971436695547746566632900220776958491723520548266012533254163283882368218151865439729080869547280986879926718919138833370119645455856327232453154937600946615456340870952997157242034257154680893531033641116099463909176661891066352529354431165408459667071217199502919842313647842254749244453701136371595507131693883766387197906166330352399638303947245349181723919565130140462541071831554679355427129857035348890625630085983334986483368395789747885398356036647389659687055855310127991276260319944212608386240881788798314693453888761126525751782687022168692169699283430823984654111928312346319476674620334518849104371635987461161429320285289771878896255549399479083005580762813189177232908942761746623044070877532567316027311113046308150876072716759298689142317671995093328844411697130332996355787960236616518847381864158479413091307904075731805028945288153119671898502025000686768586441555233461125113965711558774210007154351100282168075403323819931340783874343500376604875473458650429577956684932235970842827424069962271815998254591436183086840384244015004279271987144361093647632020972865457331123237289947263183292956828491230685385273839649987935651807928434458179003945637824220007067908163748534401979188540507204252101423156966192530236197933919424909196444946951818873198969738603655919369151368375949668628427853433179289903199748491816225399499586088179581244008577349449955141825853613979307685112658656845577268675438745560140314806649197945638977287474056372915206236327701614318012900865319609361718164238891390332071267775538129269810245265170068900786395388903362602664910062036469873998118152622608522628741335678882187947206262161919298204139922283810657249969728938242469862609595450994150968099860991308730290977595460654441373932591343313165794867040931310240274381452644997756081674289957538255310612582831790463795608261027809635382839071376125281425775926698424394890146807545812489438581314292092358945345599234530845782046183675821620119155188410812932914625866571727774796759143243247724950865558713908936869943231125636700431207479789012082806464269051410179125490944062569349045679708775146860447712641756999777227372179825740129731785342262771332756850062790972596530776525261212876458789290759006249814007544699030468)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [270822702530190434909460480,232516304018746416304742626719515556492436962780151975229370903394858845509635,3464762926983458011685862041380806055693829999511032625890837060818953,25962752079892577412441267955046410,51628990855490454453220816027544430860491518852537742491817996,261155133526676654541412366,222466703393909317098969104,20365421138231644363140675460995090,74445774203715787254945616538280204307,3783433726238289540885537298453,5709671416650001251754816520731342320740636695,5709671416650001301324402345093825744422082586,696982703330798934589699265315005591984155,30831778246471320627713809648097311,32617663014660034664480,276870726549892051369924642,374785156793719442013100068,422945898536958170493931764422065896609953239317359004318295824421,3070240004454149668973682399270,3763492480676610709049088317479,3763492480381408725489834432552,51629039919282407896582907140255753080545242643198947353335850,26861305925593503569963,34535439789602838321196,295009779797257610433042478,85080895838114635599865756829499791408,33059303711606328694834,2386991415807583766335438624820,25962752096817538851017283140065333,295010812923025336249751606,3466348180898894686956422928440,577178715886279451109385750502753301633082,270830820106540948193810492,19797493857452180447155474391046208,30830530401702795198851667574823031,2228539924121150308230227040449,24339485793635942417332290862618827,51628990678875287171962191059064621112528020989969874606266761,229723357652873638582655375,32617194543530491058576,3070233959825051595825124317585,422944691641346349224290934669603622884561162486372276114950101395,3763492480381156539303864474004,2060145022143431281212756728213,5709671412660369727223117164495756429138106779,2387032521352242679496432884125,2416735833167915194939288623519,4288379048182855850182652729760,2297896000754165316753297775009,422944692671309084213024067229680713455993941127337000060951894434,28383337896205996949264678385209476127428087636432396954223130339590445476,28383337896205996949264677654413990637365118468121924191611696889115613605,24015403015424706445376282373134758,11151712112846314364934975364545932863846324649,262368634679266714182949290,2386991415808016118497273059756,2476167837747515523384649161133,19554233678300153756698561294375342,297428369414349415783274928,3070244839271966386558696987057,23041778062448813709110373809428914,2436557382677474330519436204469,28383337876454719124210253698472969657961320950557367623070493185743428023,24339961183164980600127596876306872,1742394606937594764157330903648905081035194,579285906007988436431581652728403278976458865303760303301979675076,2476149696628070683185024571846,23041728536384761556596974963694023,9087618902005669670419954672146889,302264220284781517201021386,391706724553847431879596491,1904773562742534371835039269042229597946349942165409629435288335009516063577512398,2228552017806835285576793922000,25962128096456822802563102191655377,3464771155711938621336295380058101068879885892749722593640154844273107,25962752079892577412450068075026900,388084079850313365321619926,2476144861367676229619079420375,272040631477986096472168923,212694653870081251430629978591428778460,422944692892006400664456175635613895582619722514749511904372103645,1904774467699542336124667553991315253228379110550846234943684811428896623142279646,25680714304861597833696,51628990831538268067160835627635200275115914648095171671923170,20852822964247396924877779189242341,91545704934,302267762492004611255802343,5040545601560716992998840440027482803316922856,305893063778893483495561706,17363565088512509717354553282828780,127827189928388378474147267002391793544408734130103152802845715844925189799810418579773934,85080490189924980418096507144166087151,13827159004460654736820486876101890863656540657,16950254236503935526301952709224730419492755954,213351479155266679680882796648219744760,422944693088177802516702964262188239644008909808445140943265241593,3070166259093691409269766527482,374785747035484401603123707,295005647204103770776639996,295010370201167567222086141,3464762921157155068812010770697492415654321048078489390285651276896767]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6128381372364726759075176910582309285194483428465064873269572139017349645156045205784955068913661336214626233026017162595627671602858713399080490740641907191325330945207411600873072451326847455733317304003051073134612451911677968481662797407098208613015454623558176483033410583540785280430598015717914095818423845134308813676286158929000055390158595298630325633594560604466538289999591699635596922539951215186749465021685414822381912776621075461281933107683791323632172313404073309323775409237782697377475204625638780615369888800055810403357268536152187411217694593038448484446664234329105074684776339741103714299640511746333988662318340969369159465177585559262866083854459377212646070397687353720099567278294214460682198597310511034663152981557778616872768387014066764525117417003058175459484625451391262567654543082983106826649044362151437138084438216808564923088430486618613682380160296302819267203266964397414941799020705168017083996816573321915242413483966783233782616598768478227478607361443462608427894107713852499379585814156508965059897480049367130215118928879300659581042476374618821238311796186790671538745906711352115766193740245646303335488369821388188987591384717322920544587277673683938726051393108094708705935691362024855167391401931194239337204316031115195940971829278635834574321987388710955442438385595207288503373968235190070671694719154934956628851977898848673594446711884433933293641601397898004217994569857898436559414919419368182714762759021561181760870247976131852344370451275553613960601932365301541517435394964437055564126267909060325976153812339127167768830125592750764103993175004004168101582728165613850197504300712910518806846802381976694482075501663921324174483022706626353869494951463299677047143369429716153378498957565071594569851401289137595003243781766583335620450450310764363102750726099427147402364386199296343949001437306595910724633086817228104172983485863386356831890270171535832282148909782021304467269687434107033566479919625803878560895512922579490021977613465931576293756060716235357626539613271557508894096386491550061215273460171015149817496040478188571120660963661199501888120645606013983028843036755306405416296345349804726477665211408701107738750636632191372634631753261387441575893308711063082521702893273792186776614821910168104506874268001027828388089270593204470457081760993719112280266079727053593179945964149682496487080200648445835898847488529985062238897080514077074881349167698534163205880584543372837347569815395889100260081140902428788334997529469946610059410354127800580660354208972612129172269546243165178964019288308462119640238798214795971573581200939770583824734384923052795968259711068610829426225926087104366843608945243472717392007307742996595616578035672255596353879221249486974409946889459757412409064165740607596663894017178080027415534606332162319282858170650532987735814597080139779762159247892780455463337993126179134433093200339374571623705434690752273023074724793076055915779126807215564352416412490280720027707998038068526915464258361336512013700191465818559527640874301761473102221896941374876046009442114655635402157496497272451220022836206800783589896581848211562348867563311803269566)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [270826097397764715659139585,74445774203715786664649797383481399811,36749301299813494135301,24014927624686742370886763183380999,257528356446190115056556552,37486378306074099325449,34805427028982903952681496392342026,310731423983107889223965195,3070196483124643542324197759507,25962128094038823589387852846209556,28383405301002548897454396136449708220722574892547490653134821967969295098,3763492480381156523909359508292,30831134517650892013762891859532614,232516856225812880568167095505585931363790835121811549388120820753695454960472,28383405301002548897463375968464697996139544084760836350167200330651966297,28383405307592200548358026851596387811480430906509572730388468642765249393,127827493559359158110641012279702510946938894156870572853162961114651457354314721935661983,127827493537127983701160481501238160918791533982355496542987861178658516845488621619157992,15892895697931171053266348120110844221024428438940715000085151045539461554999957553640144139722646900553904225340347088133498765251398357076827761451400394840545986128972258303]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 51281377386641027719270835935471200219919327542806357262454359922855591106404816783518924651264625849113551035091343164454786367404483710977626746808800573245268315762425278272492830091723500923247441902104209937381981112063038825204729317415689158556565568858613917648912654400869565906149313321450709394177058944325492541510504897114745194062558303724946912284517461530406810505876509105828007575543027451549225937556048058325388752967078729473751635327484033729083853795969352170315498269341546971791808424779239979132895868445495650534607372224666516586792254877253849958614419459201060609657254147852543751318865294617964126681457921015693385158724313636609084191814068994480245002065582967349946987730076811364080045925376079459615068848465295073615128122802419642944248998931740031393698222670475635454480500678567620421784765006773579831659628319271856216943014376694367170716544267744203000694683334770248343292311520277242787517406783852873609716783756643142623120515568843532267070741431316982031138538127331913598054258674680518927404905088266909422468986024225482582348570485607068242737226031942497378584795955379497311532782544972686620885708890379727826591962706948583513999820399041764290183818618462729883842943685124103027632288995211432116877105410976715995997033403577352858091529779166202581461946960123722416243156409087486299212341975907733122446774280243055496519524715731227369360735519423708895620596939433008839823051737093592495875108542603689391450353917704013069130685861657586532691913014387092580021955969564005746626306683002267065826755871450248689312936472336947016875503072450803916323720759529530288089521324739975497606493358002438877338778468260473316864330516192009523315579783150143936042134240635025610373387168767304320952331579292115831528946056565904053938358936670111014732816069248291443789619446989679430845423048848238337050553675531801161354596589912248980507245737524713941419998169023262934837656058100230422947269253972931954946099962300501584906099676841945957679915149942588889363911637689861207424796938124445289088423019593009541166547291654623050724117122859975144358564342208713779267645097195087384383752643400272900398362155426814475288034870528620716270262404635586010714429816840638340156903769926891729820791662401238981227455503599562623129293552735381195965653034304110619293720847019799272175426901491100355413327593464176106431812167349637386643683080617372527042256657372737466669906194427269956475804528984929713809534505761440458554939988253671172754123442708958538742851046448935215002280341973659410597613260051260511091978151854750108190510022575576499997107305161032671734905616643355311768188140316141844834718098375348197468300161999933634983109004690670569834114017882401683584627068023428811561885738411655504568282124408110)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5709606068474520408701089974772320432886520880,307088411101201899805121585,478752777568851908727479352,34388009943404070902841,206050948117094091949500404585345522752,422944693088165829163245682162700825799919999553178971084952607814,3464771154907537707208788590809862343995158505574166109000378644077664,25962752079897299832967334202350689,256314707251099346485910626,256319134469677043489348707,33060384707474399075429,30831481242412103922122629107850342,252571494337839955330118649648293780583,3644650234838800546445638769770,3763492480380742148762907876459,2268149173217337386396398394476,308312391481989175639514221,4090301392622498481252409875566,3109856503120181183866148920431,34481304688683962324103680413310064,253908023169185270478725872963636599922,85080734054245467983759763485796113526,23123185018779166221138430469643390,22717170333585490806856248589950079,253907698650631610280138872415893888130,33797822254624552361094,276871759909884328860097671,25962752021863400093087526422355081,362693684952237913229597835,32616690140372225662093,37192960029470452227215,35422018535405181607057,30698553024673011178643,37635645810052944600212,51628990678875286770532439943649274934862083164524545005493399,31436639006588096060570,37340461887071689809051,422944693088183794672345585194626731156204330965688136263615290526,422944691641346349223889494033440717992936442487496011066385538207,47815762257045511871648,3464762926782885070144123875027850581606272022688753842126766396578977,442483380261466868974722210,459410703171512495842434211,276876482798848542256012452,379621155166037737070304421,264782501767774642820324518,272040041236183747312164007,264782796915679820830973096,3109852876490368361153159929001,3525804362961725590651708677290,2486073775323033812326495165611,3525793483957514632296224038060,2971186667866548685143282326701,2971128636475674098945734384814,2812711000024906160495431031983,28383337892903738091212205430707235325036791331050491423184269875952393392,1109328479248702872074074791089,3367348035571725408464978877618,3464762924773918239752462062661162227591058879973064488798929810267315,2812711000024906160493820419252,1267792054142494204109090364599,20852614966144051530118307363593400,28383337873165919671918477887997871034335633057422456715539588166827547833,10142234890053606314054211425574074,20284578701906152033814639065144507,20608176124192823071773857920720060,28383337879748540895399517177275682600312119711829109727965009830436838589,9087618921352024811390322480585918,85080896363065285472934564519535353023,85080734143368688331677951454622817472,252582202588480234453816423091140697281,166172810535768285987940306368754326722,253907698650631607918955630976775789763,57163132643667681455728475384666266820,70456386216586847059251190246918003909,696981371668389068341547059906725385379022,696981374102783355927101626057038639701199,555392668548685893131951695983097139043536,15612209517943605191394862202922440310777486545,15612209523925131172426983630989572082039037138,305890702577699229794442451,23041728506159402204740819974921428,51629113479060330932563032034335316618338247726416790243155205,1904773556557801197763188353895396818407048627234792958469246014479423067271372041,20203577843105996864890802501655822,488421675008220972444622129,2476109802076023411418445225267,422944692671186352784278601356962485444581972556934077428766645563,276871612173769171545464143,2773168248785530329362929556828,3464769509403789537663839929643229524530877693556779765809198364794245,422944692671186352784278601356962485444581972556934077428766514622,38633397552462383761973696926143143209894932052705132311588211629247603785872173183138424086586940984790274678271]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 831242495934102102750305297060410972184344312756477519649379064118270309236212622011553657600125042399216943440449458115177862025820290320200873664888133384186736555017506154933584915333722730508674184184099298366039416453032464834159513549926972248902189359398964944325559799695546555768584771010681529157498420311366837219967712296503834645665124715504171067690574249412067560825630675745326832970317993372003196930779003358744580127767757765903332867725203564777434840564008724673447971015596301023818716340282664897686088809329430157457568878974556549940579362525073508161739370328212704267396224400950222420179002742740485933634940725365388806745470574897788756804192997937612667796109016514261051726117828781000370814700183122053478841824046887844361187015314326508756950532161770134841980006214219432037362176479821791748521307259918737066382116417924880048942863467800596244966826430939519766826867145158439532212129852985938560563229993028245753794192521870998246598473040082022437178289642845554258894162735041943114433421335563772673189240487224581657323063213159051247184755648520719173068904926902216261379611950993162328636343144283983665570846335248162953600933001740302485989178206624661595423884684740506628192503217762028627137899207676419178746526992815192514427008614941263548913649049851584284388262264391275731381074006802776464038952973227625709554848154643725117591918247460485538469968328748859861057434519542790017532146449326276639130196956484547818448612103074473120875032101816105962055524815562975090580870770765901190251693018876179486085638389295791652961907202199763394326365050031166631380916001652834521008165001282741229113167402607005918655207500813804617053568423731411962200577216087517773253478568060314494202598945663977960337757236052437727432171817146916451503110447422728548788131515344646134543107712094674822114954790573077323006463377043093581182935379795883727720604682965882736433122179309530099827604394227385289782787149558223458482285108583259513519044216824459671068864985180132703707049451028161198349543967029308697407545079268926325503089677349362681917976664310591663603852380949471864439496194561161566406409940460644089274595080725551468446637467480307287302293208632844118355943460450285113629276750157489337810657392250306731697884020738603981623994426190497465021451913805050304485033661958252669110997004422287582192670538279503793581292864337770015684576172563578646744217875009406349603374924795695481411719507434472081855282255678841054099451076338481155425957892615975424695763453804277967562186948811743314114601060980549010885770875415045026270108244231090697651184796110956819090254941207569801870396594584945430559629718228014213712041349753092661420793189214487106908991734048118515085706823335521273707721101453888486988074288826557216411619061456561272279357121050344219896454760577302823100186794622596321269509880372311268324848429127560376635760629834102388580034750205110603394501284242981526475463029741768866219873585414410669160695471651567836502185023996272636744394123050663789383800245589440841264776926261048705529645316376938174089425433151525446269923518236198267899987250211992695687354568417032)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [232516304018746416304742602766598464215267551579110088892179612765050127687223,9023902510641870120179054723822225934979312012560329645782,422945496753230646061519717586926303277892199569732328008948031191,422944692671216284703721917913382918848088623934267967578265525988,2228535088418015971499210841906,232516304018739832879339039633092037617715655783638599451656995053628394741557,3464762924572143615149002561801866648677490627865639780401458428420038,1047160336857774397192003033839360940744159793837669225566403948851778643636729828306126774223,70273740754609204338748660293583010363377660785051554294333455613234925867247573816604943121698955231,1380949279696226026066046913837649788122266412627702685000815087199192329171948354783998159446596636043053146241013671718079558983664,1845476250599654957140209845638915135049541649232177601709635425506992231780065279]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1340996201771933730262783837719615099257489984911781906128647339514819963522842504118358931473065857445515180751896309282249955913567663232837259986088285662046318916223179774348086120969105345864897507730865244855078961309329987281013712734606387115496416309960181753877447134596208107419697433132760657845300529881789522328662538383335533020530345271953307351077256957264921428647822436226812624251792428980914154995042266856440227804742807119985259322862430289598057923140862183911710842066904040765654917293659196568273227860754391493026817708126411383760735647118986347803285575558887988053196918911908258547896764344459272029664014970518312031511963119136451582001925190777691613893340987586872181357088490896115753065051845450733069728974016515715863464860605333723695050632838586870897447406108792684293877894775176822826049039951659664294942985336091079127318046083725840461809965524825462694468560884687567930607857609265343554540769247028124885614297532425234441343683194260518147805211097862280527560524357399301584523964713548318003005173581223645945364583064496074085966369337261807703415638115313770774786944085981062363928846088101185494690463870245431797066153414659047526289182362415971201666364635816750124290871507970893787891359059110363294842940105833722451139497379620642588818981060060662500965809081389075746533929674832696659958941781887634005054439895921173080055166331223181996321105720417673105570463959633184234434399032451070941042764139275894010024344498139048807690518098107971926978129660027284224955766989419746179754823274247789196287561670739837091982208517495994442165348476261825247373087143950005993406209222720471792939972620495161789175847519447450881298586200288595069043356280756348482374139993028055278983152193701828835188951623000735800616888505325238120931824561087402038776954703520375884868915115243195688491755703127807071368412951151006403698347710482506241728917268648212797061833010331807445396517187078416077221499362763588370300771547387587630647771161792690830979773998523450751429038931829856093704416611656609867554672207002190705650289878328370660567718248249611648041630946368979982752528392113844713419059508334732687543722678956415992206111840010015860157255879370805597797923323369868286971114937052619379233779676886890100497853857156499525210654175049985808065396005346455928558867481093836674526217122595066491292108086896962545186809283368532910891411187234162723307347592102089087598779084002023747086296499498590460822976057983488742842076786564330432299184340941152589085915729966874184818774348844818612273185903850844035634739662455442123537511402204349862035679820249680924647436948950392791228080063897351072260226686427743661946278459711425664964293433548614592663521917653247590914727949169640255955857271213619839769836264737340849979916576)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1047160338982701897787811679579823166589738841624133875083372706961442946617801225854373502996,3464762923970351006197457282693700430264566052933758801575179264630806,422944691886548635861345071738227516191985869956524338438762045634,51628990708807206525923301574991090251702116927374363949179078,28383337799108773046789525081530291109026531152708329797650738078018347208,696982703574187846202461666431055875580199,5709682305685905030615137425024102322459287848,232516303762551219712634902291824993943558239957737703933175955904146686353711,281713808976379604833345841,15416364608281867225941056737026355,1047160336857774397192003033839360940744201705686256685668436378763823501575074951089217249590,127827189557832884094029766308942118188618304268069805711659062081401328080134990826742082,2228560484568226127152182829379,1904773560423062244570146948328425571121299263413532228412078423531461393863582033,3464762923970351060075351061127338576060425533164900068378366557725012,127827189817223448131604063884280352435129734118958983441700347909182313422002640814776672,1842262738935684133750389154146,38633397588306502461226919059651656662455551863160080556607384885804571859803831611913547227375962595151869550953,8578337479538827153394006799178581884601967604728791092308225890546682855133069595784061456916843,28383337843541011925761984574507622000437004264592420392415390246410035565,1047160837763073392751703657157459907908273695978969235265916393864989066079322953521466089842,149553565999368174913347941166700077431,3109858921414632362678088966524,76738991798911685016038167299531282260972196413661281750098309,1047160338982664846129390569747652216779982703753428039395008383600721630544983062716565332457,232516303762554512328712126856331693543327114346654803498631766664507279974899,1388501611495893949047957630144004122780156,18214425638177848092610245259567399869306631536512316099361835472623306019464731304447]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 61472743184139997140703904692070581938906739718473289287367544630912787968406531710145480362751525041042761869167283125506762001108609201664301826443477435610632698358665780518197972538134168319359749515272821417901591053101932959992705240391258243460925599502868658841788730977143339279421390107798208432179305235625266146054498246937861789482270448530774359512655384863773086946453487441362859689169063196034537783299215548242448222616517060589813236544804683531136958891518361441621254890384914286231470090415573303503227568799656032486665938385596138655330476437905888192229498905926234872186579988234780006558846611272474496808235735775046555351491889478983558575248576461584279861634843845529889657538797471664846355822893787443467227679651886845200178556692542421306438588490362047824041585695394982039361839578199910255762038054412740487650993551921991920395883573984478859306748763818170317119893649584304794037487452932797484707833434423065353422631817511501355774293498014974529056476611539289704585460514141062679967798349559873722307459523636148720939546860502679289620473669521920068667717494955196296735440554306977013690688407644668539408875914866191732032489014100314152712215814027163738982933814984856002862056437993325961453037330891743086737070155590147239153527503675052145020431978295054304340349925982520446709662270594692531412636065513918878995992649101485607656897105457389975581721635078943827231011659184089907150013773618039385160030328013385925567296714376722829493441829095631887454234047368332108953413040705532164602938255987886971525464519140249930477028445074002705528904353486198811576410770131499271473785422060060343608578541698268590576713914004421039504972914058739936194062975195164436127123707234449563757081428158067020618922823591049099041102723447651077910920442816478659862375768937346717853845546641836418475906263253988176970254913607066075330212174933330659991059182901727053843958592627119212251951903574437468022536179480148844697158642723299257185727255439109537338421578713382241437423771008445544326089792902197188039429267463542251573033234702949153933976335424381203589342897399014260648205720426653167979478081446119995459661430136512493214299940474919438337788403247203865744463935422629850513816279568929095076997083707003598196006674038753711559026683851411216754020905412249372628244934099715928342960644836728989687000354197364454428011348084436208062856831712554054051654480852002722004056842867588038685466419053856244860637356810451307203449155688688421135678571700552980742720773608067181625491001462826770475575129485442439971458269135244037299684462863144536316895544860988017997645651945794627844476826996947262677608321309301782916324251166668397345497868082636298828147095870494123769333775940650006185923229257814552759148075730337576840282586411050041671996222392378269494830937803348)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [127827189557833788719726932841718864836938684776154380574598001247522195978400221683950135,3464762915131137402846644359083399834237636484291622639466203596104285,461847149182795861154800223,696982703574088819461061451322750323270291,422944692867474494638015169135098095581876148163972227948698575511,232516303762554512328712126856331693543327113778717551498564605049146176185182,28383337843537797853511042380580204397540983258433231165672353528961475423,1236237474771948237645946701200454775748410263541097325,3773395998924552176819246736239,422944692793920700103217574260684779393732551244974188345777103728,32616942341947599758193,90988513391781365462606344686618313173129752945531,1225160094415779826884457197068861739443069,295005056854228226041062270,3464762918345013491362066880834122227956860390758300481302099311633279,2139382856949714265776266060673,232516303762552865217192226496868642542008166420099650088445550385278091174889,696981374102704099959293510582974077510634,418006371292092433202909013811186479071605958455344541871107253232,162184314905402554967696391214505010164,696982698705854903083654755735878830334965,5709671416650001023973849292221371740106695670,229801432860053805445690096093146083971106577031447907979271284943764036297721,760349158121545106187659500177900970381577772560983036,4728182693698286483346403635773334381855384575]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 116048394759538584474299665228846683270526172624318302813626209290581509734021223265877136138826374210771886769714098837643721869260802015716720674235546196586048759128221780754076654393149621563850582191439507597120453361076414834699681741030208971864154737931860739238042314878047711291397636269220000866368748231033866203353307021463238909895614232239246430866147664591465920629562731684020803784647533012199217714897533032551464714593058385044815398987867378409269127864725263207449828104134526230454982683887095232419181153177109488484552249255771954152798522877747237246138627601608825258910216019450081360620866032418072452952352869758560578665310378583156558472810798730510017893260740111884517416201527006205175659695071824815940792406260069839267466754959249029370189549212962041624771531152388458194480097607545780823073538769925479613878686714978446870366287753232471777748185787336592593816198526033885158411415817020772744342334159628830944621548035380799078846183219914685499969701874737256664423058100388181784941363447844900043444520157668208076644150579374240514648011541320242135186455764514170614286436001332525883263233015801668511354094290541843590610362740953781537203358631579436996612048677813675401922682535909914196333623815079992513975338839383183970045631927996635375859692206296734375737371263413542914882112191106503750323610343288396371725560690718252219924726228520261993555824995075713079218727625016664547340360380484375707471880356952063163190635629462989089545108197062929007369267359310153191513830024518858540973866847138539960109411293100017803380596073373372116354445432895930806304527333716865255011958674347292653999086635508076402088025024165399108102258439022935456234539641735469536685545532428541022978373947767573576551684571810651906324975828659332759403473930012493365133404006992112776238251358693885624739084594493658231303479858955743307409458767545767352565479808001262262674327615226017405955912790996786148953066320131537141399109080372226807594961263960283891691693952347903692603927793456940542520276367537256477943925072881154839391463545690772746319468180710936199302553527386387686028665002490974694239141514092120888442699509746916911886334888345470026635467037849202667621335735270391862533395471676701863633961196023678847886483081840664663858184733102314325149163317224754471407108232662883070289595406496443144966417513996365003316600534103803710279164978329408795629441234960596349699990093387489280050821394564871013609663791309268761025174588866547998521656435247767786481124180994239290167229318898978638093499172571525207117556595929534418334169957633254711974896481242556978155220779866749641539942355090432765165903103098201872257864647304685652477046104347850459517650048210590891200800555441408378112200626529188549360801048954769211134094931376657702655216067485024631733541643100690516624116571405392707325949)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3070244840157428127491186435182,28383337861639954922088567468738928691870169785358307173761815790777803932,307094609207254655270560926,10385851542738602978499239236576443,430393531643407235837732029,19797890041790804217986280237180096,34536502762275232359617,374785747035486605189784772,461828554846755158048351430,232516304018736539661395748104574386637345871093434500998927436953095708255433,1822466577016127052733388956874,2525695110135119790055116448972,3783299521305050719057461847246,37340209683300512244944,285340734711847580704875729,3644784439772309608445980976338,30830530399283172329801207826523347,3763492480381246611295070233812,379621450331966117467989205,276871169560024181851694294,3464762924773967288589235830865697224139367302075783161216889229583575,295005647258153567937766616,25962752096817538851017276697388249,32322569069099636368602,33059411971728812844255,22433835080338885354721,4169507788863406813614909301986,28383337869865870770650333208339440147172265352611053714065864801372775652,422945697620492162918999685890674457475496941413957163146741196006,307100807313368986607199463,37486918810581583504618,23319422911065019688172,307094019776269566512964846,232516303776070688771221068611427294764386217117509589944797256616734826079471,20203696714369596246749858442814706,291385954105731089848116469,2832519253416520878227651765500,696982703574168062137769316963768482571517,85080734143406172115689785660422923520,85080896432393562271902303833058977027,252572792570510914065176166085881144580,10385851605610567035968202602882311,1053714924651991962367140609291533174364189976364360970,28383337807336295833338669628023299121570626809920432522298123982570693900,22717170354137377494408116401022221,94229996816,3763492480380958365525756192017,22067737067318341706502417332708646,29856974723797830474765014058444084,85075865770817532749033080858889463095,31073919280669985137337926851470648,2466271563903627561574280111418,253902021709162212166837563,3070244840157428127488770417980,128622091088706546979642891466811168208371040658751,1916655063575693999298098441904903649043782,3644650234838854613822638237000,3109815400085126236027799643466,37931064005960353719627,45749042318667342390605,24015403058946036005546125238117711,15603904977130206653180243525647998284446442352906018683913205414935293025401490842962,45168492856313384031398010462060670708096668861949311620568363439059314005,3783299521305122741461758977367,295010370147117773816505692,473917517606792294112372061,191031531319292801675961694,270822702007711306288637279,696982703330798934589404045295049543492961,78429725772089539681106878219762541923,15603904977130206653180243525647986310363215457711211703736790648934127705881359557988,43401645791534999701814712961317752178976174731535242279773737512530486629,44726781090118787949002186086874941065846787654191956498364942163499951463,45058064914764735010799054368264238314816373533011494425024327905396565352,43732929616180946763611581242707049427945760610354780206433123254427100521,44726781090118787949002186086874941093098720302347315870376526742654199147,43401645791534999701814712961317752206228107379690601651785322091684734316,45168492856313384031398010462060670694803658628410861237895343713823106413,43843357557729595784210537336503481807933045705754147019304139062853641582,45058064914764735010799054368264238319470213100233239130175608256140846447,5298052464786987268287928828285858423611859224681707270440784673809776,15603904977130206653180243525647998284446130131576892029466686755096882622569849693553,1904773556778589679343291446001945607538365780879222790435955281314143884724544882,1904773556778589679343291446001955108771042753052293769977997024904697422755571059,232516303317698935466710381592035535738642043882369339046935078809656122844532,15603904977130206653180243525647998288831170315908185831216086575883949221379775341941,43732929616180946763611581242707049439243224999045250147909572941382067574,15603904977130206653180243525647986307439944535989416797595944111687454804659224585591,1904773556778589679343291446001954012243314218380824578865699414324261696135439736,1904773556778589679343291446001945607538327663272520435617472207172345497248900474,295009779797226828402894204,127827189572650652902852554962510602398752516206301492378234044410890506704969278022690174,56377825827973983315327,7871896530921538431121835529079373147711712022370707414085272778086226965449065702418277927832149993992693121,28383337876447487240847288908167169261148989844431973244993223242897958274,15603904977130206653180243525647986310363215419593604190145005514458794596330392200580,18199324637372302392809303040918930968256914824,18093989320935847619412965905245577,28558900526089675608296524681815435,1383065732876925170937444827495326632322444,1904773562190313784251792591501489306475084307409059595200000740133521766986196365,32765309057824266593679,33059159596418252842385,2466273990020326920764349261202,127827189572650652902852554962510602434674765128707274265525862843931245330021182687356307,31732093114755835897236,30812860454989011353533718268524457753705351966296457203157293328320570774,2416724952245188803124070229399,162184315222353895374032518914072782232,3070215825937757376390993782175,26861594019615182005665,274490611761449387114373338842778412455,31879288760580645823913,274490611761449387114373297056504292783,3464762915934606424975042835408495942614345204234151592682029377824176,257528946742000473761555889,3763492480381300654490329720242,31436566948994058134966,3464762924773918203822905765824177747106862995189788056257626997958072,29856974723800044570495393638950329,374784271350003903954625981,696981374102545643634264981916586035652030,20852842771282268052897047068255680,696981374102753636903678039636835883820481,85080733578840224238141605506566137284,308312833789489383155115461,3179184781838457049551477843398,252580904543996712395385896879654741450,824296338862072477711730861545337659190376843911376419737753018420528562919746324728757104503044717094350,696967412583883564674636817351792330417616,3763492480381408787072150283729,22717170333583424789534391629161938,3763492480381246578311063053780,257527913670236370182448597,696967412583883564673603673563082477544918,3773530191904228770297868199383,475120244689819433395430872,10347234365578887365749466557389020941961578029096750638582782662803803021300076031576593350305244,232516304018746415701772950433048752779337607703943474298504719732724128982494,127827189572650652902852554962108303830545467609541108587912599336458193607984261426783711,473913090099949039000692192,28383337879748540895378563626918617787048626148420041511731925391523096036,28383405300998732174396999147995906611024665774356410167353183680850732518,252571818856393613757007678943158773224,28383337807336295833395550907666268091469108411599849020957863882248693228,10385851615274890025139938101011949,526859289203391141149380447996189729151819044812236272,259945322245334287285593585,30992789678531565876379096182629874,4107749086650344950,422944691641346350320729373105212700505830321847928334206974731767,37487135018548069377529,24015472387221949565587707439228410,252573928226992393678359785033706677755,22716853391916786698027702912460284,252571494337839955330280858405085029885,257528356446190115055904255]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 82817889070518991823938883255641275517906203749290520458633289052806909826534426821437198611351568234198682875291959463733975023590163737786246955064448026976387458243102099033030559933972841354102257860856835521191470323038870932461031016899764896555316008583826070457056532747430859320539264645908219893785870368228181597421500097846826631365136187010155669773723494479652239163887264204565208665307246044407136941712394767805157568936611633815085426152483137216359268571010721993594556356775510829435533179805098844965070261255472203848149909050389200479391269655180428209011965632153056447227139809708826614965277776336342552519249300560534259922239105502035802480492438387536615260318816398005905302462244724264090943996879522196609224034171769100418741477780686554812839335788268205207344262566512143087254973951348199525338582475976640796225120787489543411611493513124640940518278785088834996813379313942147523438366351033675833819635175746330456111120356042727667303144489035229183215972169358006049358769069350048448910659986703388994995747254323230683657383547185520167211626338643965524775628041545630423672994814202688313471220010025866492605942730250917030232013032637931092003740973887444354656496226218155785041026309022715879815291213164126765688148034129310303149696923190512742165279747395310853634180570285233565069722617987481879325193889446246887281064564562854981523409392551557161769421127519139444736062659508556001262190070896471798199441261512206835854420802569680127935907279944339515511796097587833592311702607544850045871563103056149487475535840777359954148893729788782537811462202328248037468285945145103002641078730519888434249120005735182587173514862661092208429963826665969535861974516098143172922205558063746308311913738668854373564790024513343395934549610552312656832949914436491921480797755522734268607005488864273170825756633545938719014591311499575592179834718604662920658979906405766556805436957958612141176902333998773608302046069389325785928411996156496588828797825809731450336682344200000361443993231614767946920017036481205696879291684234118564415547942934204832297312118507424134391080822885405644426892535386922391721652470302316262313640165584630591222159381668816657598507708603160573365879220872754808642919344882460818017313963185253097224253725721231399865030618876445216090923008085903529019131684612830840586700459089375923070614818491947222751131841438755599056820693456320343008254899903325105681556441045190234778878093017314081371451730023160908720910912748768290702340515217269086290678045657201769842663329255671130713408129880125220674320073004070129574977637970436309128497550574118794692529920797052447801100968040640824623267113318278521904003007322268411503846906729213495087351351701504863204682450312492676716031822478966622774661727241434582226670287998010652844837495102607725175023527188300179640682556124606273459383472873448629105901016818286670256769130790692443671192216025580556932220982665176700265454728941704892829992899551957042370955197165648869679649003019698235468237264813968604354182721374138475774168914034846622671143770428061765649898882420725028942168451254633240130045600513359999517078156549279594108646915260650901032819851361586269284454234531588960058358360925879800046127764074817778677672382381104462500267941720792562006101645737846801964846952465172441445878781317503998096273639673717088676669045141295338735006240087453513317044753270606660507006178431377504593531042143097716436521860247576989270476671478039118435856517834534856776879040)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [473914123135642561435084288,31436512846421143692804,3464771154907071798632446318944233027973351000673102409355644808111621,37340155633507915408903,34831578539479455081992,308310325320560923475387913,422944692965566186990100801492209116465721084907348365006141826570,2169098254481609867387779130891,28383337892912175251635223157296678056316553475800614425065574563694159372,422944692867474488061213047203820853244355278240759072467725493773,3464762915934606424975042835408479991634412647900372194941145493448206,10385802025136883935279261779666447,85080733846238899648816541357413541392,1904773556778589679343291446001942684267444059084316550549378155334525848654063121,28383337879748540895375564260183405430900918669942772536674380021719016978,33507134947786305012361049418704403,28383337879747937925723230710471969500957043503328178861781347695720310292,1904773556778589679343291446001951453901759694774609886492310243464208324747372053,10385831735697826784416854743262742,696981373615767788966780207746581601232407,85080895838114635157125884663571359256,15700938852936934795113574174210047139876972057,51628990840523947605156060652032179729570171220075680619210269,4090226434055945436083524838945,1904773556226449971603863875321005217826938458097614102768002463786093794493900323,1904773556778589679343291446001951453544876986884193250356802334434661173939185189,85079029856431099203446874917504689702,7850815194895731525790035860021832720237733416,3464762915934606424968099319827062881051151423109436713343091177596458,2466237717670549623838492698156,297428516934256595875505709,301055737096939455872968238,297427631472515647007335983,422944691886548635860363686502327011847064382703716579512396195376,270825063713431874027038259,12750435710785449008319425147878882961005346959905973273683763199567117340446482249939665459914297,206047540632656924623975972156086724155,2476177510334555939558418130492,29856974723800044444341829394277949,25231872200905842596323598260545086,85080734004733911041550745019358291521,127827189572650652902852554962108573633582530616080479107861222994107452685236153364981314,10385831787687245000189298854504003,3109852884902137712962876286532,36749859820935689578058,85080895838114635157125884663303546445,1904773556778589679343291446001951453901727027667385565536337324435482100809999951,307100955878227854523049554,3464762923970449178700986070312232804525068139190970783001734332458579,180784176036588914836150370941794526805,276871759909884330202277463,10385851615281973592885236000532056,304684285605361614123312729,2074519502297913808192951903103863506019937,336095397918854265183118947,276875449258699078823487082,166173459780896683451999504693614683755,70455412472758985807693058785398695532,287752387290192793134278253,30911660040108546434440618560202350,147561671156641343425593460808686708339,1904773560864854880731717138716397694868533316031007001099312594881891892319921781,28383351381112830746296635207980770355485792302086762132544460436271965816,3464762924773918203823636561336909674858238032311911375403773097584250,28383337879747937925723230710471909598632718328563493908582576842846676603,151546921076557315087465407751392011900,264781025523790604961162879,295012731618624761379268224,307098446130153936842040961,252573928226992393530623672071119349379,422944691763948992591761752654727012639457876056307526958322722437,3464772800411531055090015332427062684400386333289187582074148837303946,85080734054267234994841383487504131723,24340010752750362258767647353644685,232516303843470552225221579579383530573882528244739885279156142548446849443473,696981373372557189078478699465363457353363,270826244305052601908143764,257528946796050266359768725,680636519618447659082907559281480765580952,183777976041308259002787481,156761216656802493769066026936412838266050244814490,232516304018660840023222062085470447369414116347506213215131121435972612302492,2228543553112470649139099870878,2416730996874286876269943760543,2080014525801965721247528984259043729516192,3464769509402391883769811108593010586720645189925928842622907756488353,1546391966025558247244066780049641835210405,15603904977130206653180243525647950389575883897682881191945945768624969452774377072294,29856974723800339592255804840257191,8578337480533230785168737323031649115337960642951131155452244710544053325543295155683404546254518,3783299521305122776650426033851,24339961177118580614634365438305980,28383337896203787335870090338396338608602027146427997525190801171866887870,274495966981185901733040030688575137476,85079760379748292823213050645212341960,422944691641346349223889510365664777653861016609456832736890726089,1383031172137163905882826822793440141944530,1904778086201602989891756298821088240435552060010615473646313439411570226051851988,2228553225847589487036609439445,383170292175554483747653374970550822780598038802736865,26043881732821378109749656523024109,15603904977130206653180243525672575090725828752697418533367369247754907369242815801070,301058836564314606005331695,23041778053987071111786897221494513,25476925075622780022012931720259315,2386991415808124235677608486644,15603904977130206653185185663676739464050679695419504475262148744786324762335468332808,14006555826428095419675884380261923514299492105,2139382854588404916955612620554,150907136388371561561617567656981333697367911442192,252573928345834637301749856926650246929,19798008898543603658876574001178388,302259497341767516307957525,10170359478247810324301015432724807477969725219,28383337868221169731394114798204193617118285031954818675315901439646017317,696982703573979861395529346022009296398159,3464762915934704507685005724184295711906658441715887998418962330068839,2466271563903735654562407262056,232516303762554511926977615785737984287696935542720961784666645497815747176352,1904773560422846560060296071195559525129844114078101439674607054872770646610192351,925119030455898667647482870138278055761386805262194979414716953756715971643436592490504153083182951868415]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1363791734503758233525177975557621684538961401778429604610138287202533063896904311706342551507441864351823102219597946060502429508090127491209706726362848722882165504593195059879803676075586739428152371186842616884865727965261019176224899535791324345625313413054192595391722235836686761596619556106282892926772741187185322901540218623645934562993363117274787067116393767791016163423773771198451831041209111721750082414629932714582754251613849602083247043514124483684184439051554822333061876959676619215283783035613410375091875262820557536846649692206904643410075327889315152282158935007700593083650968430557687769577819916737417320625978130485487092069141674203821168858284646976520171201910994343781081812951380804350705931404907122021957018671752781178913693953510181261174409263981090227775545591988798930065327868304399696746155884351619328974175558361863815468659027633166948922741503388268208408892519361022603256926155616035826675626682310705237525690878553618248640715476319557846435429311452653881964632447104038070716439504159283042948872858723776715252161926747655471639861796760994176175640048022702268771545298916420094596993045751056874118335988246584127662397623325809669840200266656650687133990649516912309136291943066983311777061451573733338877995588277335618294135444749549428531953344144566998121941501960768372530860048475023837603629500932960938617598635071182634408353968222267713655524209842390107948161333353236841705624090937829092921856713159053532783986797657751740566708753422458285966514239300319606104379204058050254533524833109136956380195895865390415650741875937187643783826743552154069263657727073855281921202592581767032550708945710934277591250172169414932044474447795413596665311695411597853289417053198145032137844178836948042407915741101017964954965679537466659849323963460918399640615429233256422647849365860282281778302417020109336962845364046446160093312002491078066744283276875094951580015061763753368137837421825901758117356074448780464330447300162599775927048818949072736211395164136664820655272943575768595594821089645751259016263046302958221038416218453310194585342028727380926887573802176911859908160184694796374741117099628650701357422444409822908848799193774953061148440173778200932648752691312088422913922889545513716644526313357849237608535176608859997177290549807520254856271684669774284471274937594657032601261288257731761817050751197456706612446886455277176686411522121542913147318299756385288683451164116778161298132808197094205974177125784708831981387243144154520507408559732618995897263264479875620110080977527524150287808317089646157631877443330815398111085705382010792122301187418589459638854843647691312766142408699142427905265561210599277261711363700997392172576749411850151965235144054426283421777942591644364942706952333635135181735076353388848291833170979622653274923640583983330632285495002428130258406957333699483680821248048692719227100828991921368935358909436421077790511013318081544843565026405333708144455683019410290701695068852858095704633097459999710199888807079056042273204009897118917938044883482724223230225817532115046897030207208114564154925698877551026681163471693483589286980431563654854255831408845053214170374471374464659508789587611184500172394743744535905424395267332363488117194666340043145798786139931934371321247474265878827778821094607161881194541567320391678072706)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28383337861639954922088561622598558552215019079419223826550710158557620257,1904777181576552922964668608147230234584877959311100249515268772291434048830482568,232516745797892723478293592513424465034883512567394830702835685345656367392905,3763492480381246631096749009034,301049243176385011509766285,127827250703519169362401256496731174904256024923828260761055511127410673173385344009021591,301050128674143745096689817,167502525319324692124102191981284436124,23071097873266734805498431603447954089736275856326952999938451626094812820240195299487,232516303776069045476644919971517624138296094349721775749327772875492300859553,20284846164660682256897749648844963,23319422840687685445797,379619974628471217819822246,213349856354515998466567698872810678445,5709557067813683773750473736338643430239381678,19472905956179158684737846124128433,85080734143383199721626390246577940659,11240904201946239534567874542024647284098214070,19797969280834093634738913020618935,168167626293144642125332160143993219256,3525789855851890149130914539706,29856974723799454148540266781780156,51628990852490355539936635936412494348059439696220137156683969,232516414514100987220668243596766378924408908784439892380274859698487166937283,31140950614475461437636,34535710009978527066309,2476177509301538271429877999815,252571494337839955330280902384207964360,19797890041791246993900453969012937,232516303317698935466710381592035491126273247256626417385060365826600916134092,1219710258334838891068355997659837873006799,28558900509164714061609924083755217,22717170333585490824870647099402451,2971186667128732985183248459989,19472975300166533287449279930706136,1822467786679834455706182002910,37634745028551598254305,308303831273901293109586147,31584104822205691111652,127827189572650652902852554962108549128621114985190259003979621330329443935635617434478824,3464762923366694879673238948894029095822074397694283084598837368498412,2466271567593102496904482957549,257528799168006098885650670,343786148261155621083594538437114397839394023689532922954738908571358282557681,1017791214406333026447228085247235521181757004785002741,85080896432393559910628975008767977720,232516303654701560016688418875905943408210859941883783369754116198634015860986,33507798525965078973630738949122300,232516414514012129572813852510215516524461106921382482668458559231716945209597,190101509330620783361702694437496826110,1904773556778589679343291446004953014539862875016374153304065328780572403923069184,3070159005391055660314035693825,22717259485820206041787909137967362,1388518230497209830032462206716756895017219,1307904923996312718037244984513783289997342677987624235557662406543613030264017700678749333783,284086703297816961370299378606359153028301531000882750232651130345188550191390,10705599161022448156507879813536130634743720225,422945496753371339710406283626199774695781774517905121274384787747,2693854246192123169167184013607,212686865177167964631703080961911335208,2080058390325826637983610346104371633105193,277154422952923298767151708064971565356,3763492480381246622286159456557,6302367029883692202871496774271024994234748242617356757336,304677644146914148392282457,37192960029470448068954,290170534095339431124183387,275659882268902548737272156,34535439787401395218781,34535655960183509002590,290170534095326230542199135,1904773556778589679343291446001951453901759699427638147428807452262466760971790688,167502525477800362327216208232658151777,43291217849986350681215756867521319796330109126007549591089865910823856482,43843357557729595784210537336503481832526197843781180515502867848727800163,44726781090118787949002186086874941090439939792218989994563670949374110052,5298052464786987268287928828285858420285177579533110629855192567392613,5459812144789891107055930918807976204327000446068354064741814228887910,5513732038124192386645264948982015465674274734913435209704021449386343,5351972358121288547877262858459897681632451868378191774817399787891048,37192960029468032149865,2169098254481609845396737534314,166172485670591416561054809473175431531,2486073775323033812324343785836,37192905966481294403949,1904773556778589679343291446001952915581802994577257327815757660534287429512866158,232516303317698935466710381592035268015356809968966439857107996329150326942063,1904773556778589679343291446001952916117086220203635965724619943345208645187971440,232516303317698935466710381592035401885170192673440500349816823037629601589617,35422018535405177448818,1904773556778589679343291446001952915581841107532472983876123707877843386889841011,5513732038124192386645264948982015467296956648187171828682661552630132,100622111677499081751920271184733600975387798329025441862518679006412178090789346280365857483281836405,151546921036939606610116493107076180342,34978161645170424457591,15603904977130206653180243525648016251052382233001732269996794149494952440822521309560,232516303317698935466710381592035267950013955051395822431326106781627393157497,15603904977130206653180243525648019242380680006845761609846340697522882407865741388154,4866693318112577031573256586893544329506983268772461470157534803405179,25962752094404409668349484321450364,6302367029883692202871496774271041920524586587915809630619,10714357137377793786161110913136909419243904095194319137645739650282401053401563469285026274519464,51629113479052656799902087114372076459168173648699021882993082,1904778086533655233903394643511352205713993321299767418998348667997703493596916200,575683852261526291828785640945947547393165146512069323749346610911881572992031257675408440125051640916479]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 747832728327252700243217549147685919297781504079411996682009754063599433999386261742305912520651880839126935104062113239032050566172265491747736828086382564385882750068700557880007994928455525098425319549988079353836687625180780052431994042631557550571266051885514217417848271122642941179623722604766107644383544562365088693528110251548917489734381143408501655582862119207597551454951406069653242465045824287540769091330451992368460606367444184328701161341451824592297296060136582089159676398683720279504437763531326292830469997045521348851272859221380849527359727898097510192057477399457812497540005673378030491998149394751178434631899132881422115424509388317340564919631715968072573810953597411133728346663641670373700528144772775364712784811261344320720229081271749114029295305515575677354921317538376120187022215034402556378890941806095409545349882805716804927930538609799523558193660544023175793362723188103463894487831920745092957324277574714817595061486148061286780558431047409385648684485925693171601956077198696968702028865620297707253568855613679649399511890896611790394183776120475955701092433166202350565133138261082417675078981046928854832158349940759310263568678981886943696743301926167085529846614900048445137057342853515254085774286172140024532587722559275067050976099927113826596505417583713951824699259421079357236904692643958419950602923307732832012788655411856536979011613022988514344737423403369183479979787643973688343827402263333847519367317476086998629583479011723642413591545270871677354689815634508070722583731063861897164785924277654605281039910047879677632280676716559497683647877530735192527089130893725247406470015250501106997664986042022854035855377879450658624533451165833652933698075791248112193412832586405833316352218983186043412558534045207520700495303927273631424945900857005665832660544989977327604335088308196035636901904485895338735844344548180859227202335100032635311975130077160036094336039242311992960835965620473548810120151960080823930828176201044041611455251559020184722456683784204659101636830086888315832280623645136847484144180801708210130007505257810555786146496076926091494811291954009350639959658251036260349589923303989140658803310914713723129974455311377728672734024896173343620964620807202625508850127106194595078373233865815904646272583181556395230825641037570384719158052869770397476454820115552921725749233815776353280205297445965456111043737142446914959326564100945740413761643342472943871872947078929300368048125718078860967100232879671656646495471866529806251588322711076206715610267592644339289365972282660269356092067955648855798190503912273095679286396744970097809336821983839680056811602114307767101549033474476392583347795685431498912909824114329641322606178199875115644152837296136890852209566076494808721655167967848957987814241067909596359280980294061924918494236506152039874223462518549544153461885203616821559744647458483542958026401828786720858918203068380622922771005269557900133586416724545373959731126191219805481725931701652481934945224527755953360801983851454920401918656985954052577903574039362866965328225225126548084654493167588338988465089723388486807844160464239701187935466173695229522344247259952674618027983637183202298661505687242040)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2466273990020272877568820816516,696969406425897053925368457537443566365318,19797454239743702809986264134232783,24339485793635942417332294083848913,422945697620492162918999674999644874021764792935221839868766104322,25962752094399687247816815367072515,232516303317698935466710381592035089587613162557053891162087128845444272237316,878084388734145119891136946132912346475529765902490595011808256037603613650154370639722822645177358461701,5284572491453411948390595320742348607950452766916255358433907448916742,5351972358121288547877262858459897684634545627972606789636666474539783,5459812144789891107055930918807976207329094205662769079561080915536648,5405892251455589827466596888633936945981819916817687934598873695038218,5500252064790617066747931441438505653664108094871967075693205822286603,5338492384787713227979929350916387869622285228336723640806584160791308,5459812144789891107055930918807976207653652378238156216971550406912781,5298052464786987268287928828285858423611829511702912782084928745417486,5500252064790617066747931441438505654232203747585146699970321971063567,646734920017942781773428812046613577101057032344280182093519956752,232516303317698935466710381592035268015355480740970654941235092522090046302993,232516303317698935466710381592034375887538906358661249745977000476141328411410,28383337807336295833338669627933992677654805817470477125522520341081402131,232516303317698935466710381592035268080699001489681844094878621063062179719956,5338492384787713227979929350916387871001350418801567807567749566081813,232516303317698935466710381592033751428555740798858468262791224523633027328790,28383337807336295833338669627934009019185814535324837739760989226262244119,117300399108552015291479759351601796563144207334081939072107649887639651603635217288747600491049429785,232516303317698935466710381592035089587608509528792954664878330587008047819546,232516303317698935466710381592035089473267652636246960405149713662375004252955,1904773556778589679343291446001955108771042753051969211810257341045745469963021084,28383337807336295833338669627933992661038969092328541074134757355962149661,1904773556778589679343291446001955473923422852398164259014443967304548788720282399,232516303317698935466710381592401491032698104860377415170609234639848129604384,232516303317698935466710381592034375849421299656306431262902858677753852767009,19489302098696123332340195544269431978423949567553646879984203506990622176239382309667,85859938182098796918986461880924027611053861887635410112486101220908783286747822528021118861018180389,2416734624242149630103517408039,422944691641346352512981829096914617566833536153826147401882053416,35340406066722593663464582460329788228053358387287385330064429694598425390,24015492190628864552934718364134192,28383337856702436913847281992720656541293088403394590895497595541731060537,1742394604503705611719720784614390651333434,165508683375167337294772764128053963582,2495977296375096620244014639935,232516635369977510335185917700210086321387328872034819406732020800311754926920,11330085386055467612482233909565003729478789964,9991888187762028502123403045145905479201762128,85080895838114635157125880259350735698,3464762923166857494071228447548824973281629490889685460429337969732440,1904778086533655240491840698532998296909500107012788932162863552748285036260666274,4716002118546809339561260014691891191103049230097876836233487789188643576820280297522509213505429188165676031]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 957083520645742543391874896913689803354865841062118828887534888127400090564328063778138229236499748049808702800998746822944742557531027193192558604805213875209410691712892213436096403065467747546436707597436231788256852541184390077418053989630870577859816913026973203083431670294897039041640348732676267131721330438259133355439648553810211863741632038006142999349962971005162426625946384949982664069012950259654113313022221154358483143844456994928540980657234690131721969534019095537375795290560953725872920147356509111092943818304657379536693382296431285499679359000962046656752316837676840465976380182328893551003681550335855330295417554214565930594720347714966130212263342329293021361156531118079238970618803081430089209643320623030426261216882227944042532422743324063855673962414115532243925615231392764856117451181635738543338332219292268882094361423990132961314365466298370895041256954966020204745788435243122330648401140364005546683808226988781315028075819052266806374222438502053848326520081988231691575327027893568898489844029982760794365645678030206728339468917880597346358229089475236253712328830801186994509553621077614624605290148290500420670607366542808156143490143953728828459256459121932979974325259069853259131451422669919132394196226483442321502903622419802638217722219774133063011119974146693213351884514423394680795634052359636229494598781252813295689242515525669632199657397095076511919702589581466524437118145576822043888883301697621664875336121944325648019026323121109264511625126298241891785766243856032954170402849691810417586638673237227699264220426733639537397277298211101882510162217776269645553856252963847735810483500546796179774705573745633954100054920872135943737669650484518418553640188474566899380487106900199188831518724746525981844232486472348280534954018265232215258045333156500641600692484546627761231077887632765339324829158629212299279264687330671451692286050294638072077126259544042942248757419659842494142870969030524089530860108396229268142915684588754221312562659913972407079179284493365315466244379986784159355715555300357195461134507919575484961440752295090707743230964114356626895062957971624467286972336781201682336246688064695171453913098753087285200023937662035885523652340798734820371475170245991029012149957361714658658864222008731029205816466997858113014697136623645015332079737027914913964306995607954527400632122466988094293472950227098114767156885979300887063755052011002655547611501373441228493597300370962710556457278975284036538780055763905477088870856642992645435640641527011992170170872106219057809294524652019453428187611539057473363576130969894741530953090214922676747160539778556874944636125768788308286200925970675143699186129670179771825114392314806783604211220728324525943541838780359515928448767650760697661040348264138461977898850479990137416993003575848475957701574785121367643986282328614115313679836747792887453211040752006342277727663437606836614832296918816765582436792508628513369739638080388)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1904778086533655233903394594471494897916346859746260089797096588739704636836850781,103905757905484223298533000221757347584508687825869067357028325614579502207341794101898971486102531199,89893234766345910418460086647940982112835218091138,3464762915934606424968099319827062881538117472467596294511612769774723,29856974723800044138097054733085828,24015492190628864552934718363151493,422945697620492162918999674983029361805200458118737199597569715334,23041896886558697577210145881337046,28383337807336295833338669628023299108276156292408121676303602774289722630,162184314865784846490311425783475121418,276876334648336228391529740,85859938357287872930096615714726162958756012339709002936795611366606228123151032966869869015025495312,1904773556778589679343291446001951454347867172166808948473039210786971934509673746,208713946784002256839533280177427557652,5338492384787713227979929350916387870190380881049903265083700309568790,34805288373654612761776108930772247,3109834742898240070094595468569,212686865177167964631703074364573134106,274490611761449387114373332245171973406,696982701302033042912011419088137592024354,10385851615279612499709192360078634,422944692376977140857471268016225304175910298220513071702198889822,1904773556778589679343291446001951454303233002697767449146019935101045259284655455,83085512609118574784933910580807904608,11329932883722967681919726453223649080597327201,4543804501660824444815410620575076,1377629194755591236724185251129220162792806,232516856279795309504085411755454946321318065036337026812697826467804663950695,25962752021863400093065534578929000,1904778086202034357265953495645862863356381665624873272323470012400352537969864049,422944692695736213357576139663731902369419490048754902704740806003,3464762915934606424968099319827062881538117464005115557209208546831732,3464762915934606424968099319827062881051032580865074822859160042777974,12750720895822135836371502730275260273947894147521789277436319545983718677870396857611054595616124,4947573158114028950957257632154603224854546634209885339830581812178301,33059411797997385592190,25962128096456822802563102191660415,270826244899466171747708289,30992789678531565426005931521191298,28383337846830413955240565744524538390461042658447767870878654207825456522,270826244899602522196094347,28383337892902934573147221817415493020607759525994712705733166872134594005,18421281297408637885939644489377604210030030294,3464762926983752187973445873833922863828582182092513743704164133678564,3464762915934606424968100434907880945282885660408309172489361661275626,17971592026644772495684365929563551841551034320310919081140528213446933413436458970606,114019022366795030092251295048545162896749916633527413816743832508089929815014876346587383210106072575]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1393500270451788674176203388777404108181413244599332338483876568538015761113075062146797414292025259733043584332309670053664514229973113592773458347655489137900164948249801743869604560660112504846738050741359544871653572857608163792909244594279334498680705296450313285149820397878429922691908086372235025211414292487621002948532657458015005275491144374738711231670295226949223954167930820046621907667096411910710059957567195229113466595313978243506447686001687406405498314030093356988131500234110167229173371126499893392957338803557916303745189748340600521398517088127387031834549646260887269826688748638593761187438399601627574643137389957434418423480167393830523949465090540334711116416257229383321957494839078280013808419657711157310575707025783444351105541685283647778043212629085821416556986205803074325527170663434174552725449817008270847442935739945965197574515556364562416144250043562921445744912409146306560449224980702114827904697608240353570977275197978976737766204873040867883317166354556906293285439122437347095777984074685457733837153735087305988163257408960386532717951062223314076599698712721939050218763764371323917584271780949376886382320324379293646235271455105050698481436926704639563811951464570776843395241094666082840481031043286982698628452764766206803008389379360836672599602817724906680624913275797869354895305127456692095605170504610458977003920071112721701454112592293099700133387463404785950657003273738649087783895485385201371029513674248448204502470784668396796611951529202114747490032830728524662176493266761194104481941154840068150222851035055340046753478898413849009609102256198544393999126064045537257931052551158236530707576338096214863169580953816520086313525751078775214954558031957244418620151700706599488338661867931445800688073953255928331869701348941367750420361063780700337721023139081292077990589455033322052856527199634663594645576524919607643317455713859784752953545731985641486098271811258837194440820413359709626434466444637597210562070380591561567775653314761105251054405168210342124388593854753670900975309745453062333028417371843929797592083991860652273123712495360993166829296443519337274922765168915181720471255493993501439299243625417194893237414622493431373530730324394052653628968192815838919965644226889534919734030303183836951642720864693020929338814419938326148674117007281550034146771217609932918946657827438459951573786311226313810744257032093348518689713107050838699875365696179764373171026916025913181666781239694750499486456827530680520845162997967554547812835256383176674016137540763107413018074569713516839234234766530524565570700920311547061476774811439279509107899491085081936856442793109175524124550999109550228850704751729798811181715314073434364554379171590672594925165923149928245910862575171607084659034017316240682019210551250851231176683004211010947340928928948807861104389402784362730100755703467305704316446696844058711814753932489287866083005324337786180764912599780)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3464762926381150532136226150262327557275837152923675205456768522956299,3783299521305050683868794793484,19797771156020980372297468034068023,33426678756007510029065091068243642,127827189809819991646849042733268614421646092106598794238780150984150435084548124099489472,3464762925777984696420164520077575422866718916421289802370105941602023,3464762925777347148343245134670219191663170147488005922303994365914888,28383337887968027839227864143084614801396841962141618613869714047918583579,28383337887968027839227864143664450522075789118666044341447208647695183660,36749175161640532422575,2436561008569273250905637695409,19797949478630939486728099766906804,10616428886552806591494512167110823611964239798,232516303978234084058954663060149164414930639482184563920973181124289753952242,409780054101398353882244556481946774746944647802208155263891943413,122356330696953370899498572959772743761343148219352983357486574887392270749316670083313663]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 313495370846005481234130275655571921398058574751494018954581033745696465183238019526337768824494027989986025236272722782113807189601583718194653703404630263428089179551313647485025122684993283245377199686216864623547799332461059708627695516166738829356827781048229632500331975748731232705266757863769147243613624823024638298582526415163651047242906561511583957536765424791988535260614253276175622982598605213426867526565706970973734448006576195952401028317928586370057064621803786075253361096624147214077522342533794428295187536363682168718819534895038371508289217841458707693564970429961874004403951866192382510651099591700112955316899686823696723985022809180758113980170011331051849551773956087404497915206376508268858943356667678959261240958553646484053619101413119843266974520498432623029259624730910909122306949337171312752016388337183019559086184595924650238678570174618461347051443805867099446028448152465272962065097994663544002580656266695381383238566246835312213125659245815548664939799274773824201445986611478161769091134543674548209022873223138330674787894618313595969303375326852112461092725638757129391034033299971176915697146147339946711758570266923139289402928524718486749557708864444508409425769213551792167263118524169536304318124248720695555920185348399005048991789146916547497094533835659576168093816977324052184871555851120283648387258593497931521521089494704256928765758826502296102998788618427164841190902428915142069557051867144969714869116759245186262600346066708234748614386039520383517410339302888177943255775334187819012509404803057984126221332228229021760675600258426344389720760402639907133539622296002263164942314496808397353939135125114276970792583284663134595928988342162297320676674686268499062430035271571774240112283410567418782919403573374598315802131367742972593842910326527678086332717558536377480274224142217035223792207871114617147746385853638591848849756416389238473236461402115582979658249678551514089230529064333360262949091740762183819324630101140716001134887068793579241406940850392023621956496674355540692198662347168530616417491182640607532581004434474863377508949178301576748541897699244029258628657382146662057826254028791346715291589087623950353293662828871391978909481334602993935683249749128514813196010195891835335914758064122981369589154092454590890677685904715157903383486466260529707334405002588706062384237590992267691339070780990627858038822983075466125227368855017396286783267667523368055271211238420998385502914632401758806215691739787451270541074110948639249427578984613642426267960044673513517831633952907694910887769456097571600585713982150757842870204568321889339794434933457740704798145027389974255846561983575590473883050310324851789869322405165066858827615619903548826075768282021739470357437512513584258426960440684149398955956106944292501002336611732434736778349)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51628990708807206525923301574991090295223741581406193591431219,422944693088055071819243790851304155539636313525996966955214352466,3070215825937757376390993588308,1904773561417048541282003324549365865051498700552642668470720369465899999195738200,51628990822558802810232047739587588782493467869276663383502937,51628990822558802810232047738451773844688974325535617311486042,51628990822558802810232047740885662997127174776409287465807963,51628990822558802810232047739263070228835041142493507362926685,51628990822558802810232047739912107336151894596059819404079198,34683500108955326230623,34683752310534458978400,34093276356190658506849,30256281531265033842786,34093528557769791254627,32322316867520503623780,36750202129710532735077,31879811257309774590054,302267762221753456221335655,287759176754973586400718952,276876482852898336198144105,301058836402119036642308202,28383337807336295833338669627934085248418504263190083292007093493329473643,280504588657459513487667308,33507808469383044645146487315411053,3070233959382329738054484144238,2337507670063300966395765469295,85080896155033330433595143931388801136,30831778362528642248748757804822641,20528215268028023045654385540903027,10385237513598046985390305850470516,20203548137384151657264068176785526,33507134947786305012396238086385783,422944691886548635860363686502327011540016566006350862714621833336,253908023169185268706937721962045550713,1904773556778589679343291446001955108771042748400239064696430024538915130775089275,85079273245348761317871070309357367420,1372178029771351357195844559624349263769726,1267804152256100289898004000895,10385831793727151623679987471003778,3464762913925909328765813203712100382109970582231264355661524709060739,422944691886548635860363686500996810107412918624663212575789985952,3464762921157964229457686159745794166765475906139808112795525699252390,12282972616882212127919954978605177545820450644974372488629697188369281711465579734629215528694150,3070244840157428127490381033864,23071490642747304388184749258582240977237256466927233695128866443460029744526088122769,28383337807337300194211101458822410616400344278554955086631183697199411618,28383337807336295833356639888074068138153936572714616160838800570978316708,138856661111403158034662780755397139933030178009583,28383337859994450364767356676703638184543273664629079163776853569876963832,109625290238385477457649492281969434623558860059132,1173419207916921166618909928506309557553926287434887679]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 91383920444314666464437261090820630888553054519502831820547298618123548507961928044480275978765962518415304379400889172873751035194838598492558028668764846126982855429186127574913217124430642554106482578740688838001474501493692297675765420515576263213676780099639616074672092040965616819406952021066682186716562753110186306929559727485537948165815723388156455824493648068946638335267371362109566808072367483565210401966983763398216837227848842665813950134610024997396751561014229448066216958737721348899956176343366274048053156598868103145310956779427362077375406068849776510642033447038311381078812623524449986773649511346772614195070874220051719981667025657225861516517282006203163264222976278422628896743011660561694867731525745505614480727358632616681545761192456767829348070330181647221345367064557769863288336585070303809931842065309935388578037904921951220211709896466884068456793299714498028117759615414889258063718906854867470874394328834499560962373156241506383621138288554992975704140385280564087445643544134197591276625911327937937997614889474721025299070164421398146494231977677019067036984098579564957167080145872093310567450630502274202836516781978969300571881557973038919790699321658185905090484967461082825112522972250360465460961329238490144931702096743533980073653820367296464129967014501324044548057604820229891992137841081327130115275641946679104530234939062185127631992577820421589990282683333177585867158460407974544947733783582771763751883047744755958603842138386418404776376154601689426300024807966809419144280637050847581821836276987188021861256360792136722424842403050959558793754187286058572860980277353533776896798020005419048888878905962626137909871562810884782041081492858763579472232254408107297571680671037916445633148254035164767200229919486840199529416503980756854341565723478622581379012027810993160095353459194726251668216924996531489485571622473183838316524038706506102935821661807853639997898871006678718025366799498615558278568963037035140034965363158953385142253293319605246046751006543030063721737602594171128040859571151787933278747717277846918388117064563335186608962781064898405135555739067611875576036797236189873466799384096730073518268883544837129412408603380594903082341620911469149154813189558037046112506954232349457917147771166173871610854245777240515873129808916797721796252269001564511590498983788002823396025159651986787713869402319499491864135089266040060951089990022510646618677635732177877263236506305752590202427532568625884152107244364477817713698908314337244945219511381365520185805575850197533149532341963377400929114764813814458158648095117869632783567244581954365710581281534015835287119131769287635844534017019967824251492246845837117684182802292304230938781234155338585990045015960809954054734432530165682058555321775518710018455634986454340466857800494593442447922454240449936514261402933660257699625342012593615710054534782889732971037127461763559150779338516574917814041317231075586499161762380599042313878292752109160)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [24792463857899012740845954511650334193532807607200028201204739573718585816227150424948124780861430368227023748552403563229698,46773717306586240529583034647882011863333064159747,232516303978234084058954624150225832247445358586557144101254850533812670870031,85080896313489655462177864517324026556,13381971624003563297959823989270695592199369439,28383351381104996285743878480250917534520427611095316235406721874748420832,213351479175094277214083173126054523620,10385237513598046967382504410755814,85080734004695224087031339010191209193,696981372966463275720961035451447728976621,3464762915934606424970292821260917258104065299660486467209157569065724,696982698705854903083654755735874267034367,3070244839714706269717056500480,147223281882273976284646325694984616656045383271566136827022682212395513721030819220894465,2080014540567569833150925644613477519569666,4169581540422097160881078219602,10385831793731874098249247635714935,422944691886548635860631447903837993891496139648516242885533676415,3464762915934606424970292821228240845959136376001678277553602423600002,3070159005391055660314035794819,1904777181576404646553226729254554067532451854263981348230120428580704657066603405,1904773556778589679343291446001951453901792369193643156789771711744229346816177039,1742394607262351078466955332854769214043024,1742369349171785698318135648333233478611858,1307904924300277151035862343265450255470092939739930158071007591151309542491801247394116187110,13203641920893782702312004390577990345501225963,3783299521305122719464814523373,3853668933277319796219004393713180850759938554599826225121930723141278922456203862425775123634246367402711193433051804671]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 43496257001585149642803979653159066244091673937789313151087842210887519813792930581647090207554226751488330726762035441360068276718860920644909582780634312171565454639460044823839457543441630688290407440182097992541050766976416632109364180221746924978415638109413976763535976134531231659364500895965400919483152717742867268686474632848697732135047579159849209127672421500775557133337377551105237023391699836023700393304891058540280534670890385049218064133876809592715511101812978116667566632651486993682718191965865954211960766536831093203825831860416225514553372334147884211800167408124330110823817949188177002018484934572041673723039268862104954125249323048736908916322833680981463449860455910366977661290674418682408778548187274554542130136217968473008485657499872849301754214720751193963549084446599042823556091458389074645936926795546987376029433859776459846020999967526341283517796934315452187166691737883294572576553523849766218388593044036853803450699873902106815071641723626292825716887961483745068026785563911063369822072954517338827261112873851610877800300563128380094675337699436605469196986401638565361624543318295512215285299366556490832304933108214978359525991761731173916518183431074155350298034120282578798222619325020452057797913785435879551749898182177763935306450124699317080350728611373752758677326889990948829136540239637648784945650675729837151474758721346536962120970893225007187909529266972465474888113659114679562284811820230982157161319508268447858322006277459051601157738402104750081181126184461049050229943519618876721174012890086429462729554638330332300620017888870331187168970851603800357794669406333504591791840470766778039767169582720166419813001941634577985385410533741307095173840780473148445795655721495402279238107082397042972749262205450202772189222183255745154194713906940036772860812362390329193556908012897970252416014015915143984735936802493288972709177225251169115769948161711846246797550688075147323524387829179820378145371216423895819693797404405186676585028368010778845749862899568514793071652283458318873350569281671777681859631265014939214015966872148881345611365414373791431882410710750312489463666542980680409582717542105200772876373396847027538935460000445623616087901812850998891805924781311509915871305149281699104735175408048904795280633743917885064743785179853625118781434816084883494730964244090605593504945353360863288338209903065443359815906645559421174125134994281383469932905032540649399478480926131956199018583807917982104392293669451954805148293884461249274130678266575479681968998021610521715587675366674783198142984726146750890139922147509206398495815314816077807483707532970633744953904176548481437998838040771413753014918763691942501943594703836875402133747576121242720127950434763781772898816009886096794504604071304570559932327986133021355239862560957764286169684546559065745317146654804590424453537770552)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1904778086201602988246251741481920707284201223063397975742909705007080612645745679,422944691886560608848267300298850191788822033655928765996394787869,18600585601120942587113599606697196462533653542,28383418780972065847799606444392089821618203809347208504206938280274342959,17485395888047403815517693126913913571232232496,18499657307960841639601579058705458,232516303910895107889970336884090593501205620859854204640704766609411418272822,280504588423245939216593976,422944692818401712621866955453789158092034895211403059530944132155,754365406381116597403136049817103084452289520145314896,270826244305052593585828948,28383337897846680226487664451066524164442112390775797117305741976265471070,85080734004727866412452663075244782688,149212574827913122853267854687571900034413448617610478853863350466542933017768792546686066,232516856225860604217699041056937567111519689747875466805203737704377273463931,3464771154908248845006511227144860729289798909754322852010410185241725,4030934971430907197938579119195935778624231791673703723243322885682302,232516856225840860573418252972917120794272140053896288985587641789626299888781,422944692793815927972993075601322251069153893884489995890012894351,8578337490480302604826603152410723871485830875646654183759114350047043039154784563051167589774485,12750720922180753455731839102244382480477449259958070906914366801978250058939000511900553860527256,1904773556778589679343291446001956568532998706650129259769530260871429929160193189,1306842482686674560739539740471879649375400,159656362792518642338530881898655137706442157437860873510247261649407447763502756178736319,23041728536385499426359923345765568,696982703574187869176331937790503431877828,180778902095102863249432230046055281888,11329606212650723580994805598259388284513727743,51628990873437328203002182403793563502589038263937131986466120,1904773556778589679343291446007946169670119997254551727142639536161217278611600730,15603904977130206653185185663676739464052464016395506616028065601846382679157218653580,1556423313109120020561995358499727425645753538390393935475108299083595339948393694052825871780,422944693235174643742369034141417510115133915309769523279373972973,28383391821025398721679740431365181472023461786461863823769815109545670127,35130401162713955124696290303981040,43843357557737229524591418674657882652130124280248460555533460905179133425,3464762924371913943615066066750113470855218206793198117163149942502899,19490481827401178547781875549378501516949170145056388011180862416858763085932428968358244640544164854199715530680987246647127235074012671]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 51582977904734933670540298419058329314471995679302346869298202340801017777229627683523145587090960652023385842887355234287188130898822527419984604521743678656056049016989573029000600646797514107443077559429531397912016638717589864622272758775864207587310613716601556751216070352617368518819840268703836400332005352627173230276324381071869286657310760433344957741079409072317059976699141639545758883693561988094173690169343848762846455107715851960785688543385797190663141109750122988844958755212215078592154777776500670186986810160512380179829060213792867844797997019179087922704044904470905783499425677646898226752235175917159209324702933388528511030931853561536370679111441496469536508672875620269657492309367341595801492418906259800748095240639290602802924698603306282466238430873611992971882861249730691563932234822342472636124931787443471289622747274004044490669448154164772428726552392896650173361341601984064116100084860762894487074722393361972556401936060706671097504852639236710670270769686308367137205773760288454534325747970662811827212517451273061959222467438852769225023503802376505755085864944028671219769065518432708016552905726308749528576110791294957984527808134923848049515275711468238111113272251838750534264766417460319154625671738535173329451948881745779988241409668432016008515634738774531234570227490476622405814526105549278481332727122874224803045449497634319940892587244039727387813242315143388241735850161460658002307593688580773397264756023373519831764146119968865812159879667662047995737400338409301905977541956847634967302384533844293118456113830058703295693934663878443731268444528230688733191347688019615963188509615644480737650531444120291014807366892558566160213710222895428561029942720433109259604910747578235949314820178701600034515099511169972896682335946151471208099503675445933963434364954306929049535264180630964939576783328607276663397353957203329367866855011793266106102500926905203249638630009526668212484817768843760225427293146430001557573767003261238843073343589906965911501851267943959498856478510861648123736464919335929777155277251062859888170340392880028190687447611840081681953724400007803601765251079030713788875517303789165415768153366291692408790678035705971871116085362622851552424492645467888058568496099983993456071415269843482964641791875798317244387763358697053668598177945845496991317261506050556587011314014408731816419016327704581797671532762089526112965496279286764998738310110172929244172384446693349674862976568942281803927116977450162586437993516536481906400748738533775895179691196232562464228772996440113287728203621815634050510701788008457727895538136657856245061576013432737107014118732499015769088434694655440999316872580819222702539970369134481191803792989110303698618338341681785779507702286672592201270772164785341350843192227989650081992942498917982996100048818062944690287730703282304630553291055171829385305328084369852434606793376408129280748)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [15603904977130206653180243525697095021937578247236842609338149513480586602121708484113,2931576218994883743416842466836,24015472386006087626070777938884117,253907698650631608804507435111357593313,2387028900330870629520073471715,422944693235174643742369034141417510115142377790506825683596916560,301056327482821820817913681,422944692916493401320198494476332210619489127469782404406019274578,270830672550521378132670291,3464762923568420431488470607294290456511575343516881734869820103374676,8578337480533230785171454292118995342594291274053652968886590460522476310249282790680969475798869,212686865177129276496447943445840836439,166173459780896683451999504693614786393,1904773556778589679343291446007946169402249695417026203107881426052593452336330586,25962752096824622490820177493931868,213351479175094277213506707967919961949,3464762915934606424969196695032907117295463702191454543854516027799457,1219719562930948034764309080835206035486628,28383337868221973298501945585152995011841086482959104514075648958068078501,422944693088177802881230945277371590367596882040152565478134298535,20284846164660239679069400882591656,28383337876456928909247340227945129462080772476810509870814031148527564713,28383337868226191731571428562140350451771439509966627294604346873353254826,3464762915934606424968100390268276928715998865993552051950816928217035,15603942082167175882667530895946487511363510582870944614441611024851937039092693088249,84764543922842141083297079054381865809438224734004389482561869346438250498914054438631456135961294847]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 931302095922920133141820327603829453119742087858624746351972496271213546872825947931249108327983519869460719852548615707604811695475028046220794418144488995577849449305191614650319320419915343725946604411150506777849093902327370138240063915990442243892097075787007903556544667445744543633094040517605649356553587692442926600395318242106500084186930671167236271742224286946676930775738976730173712601694593947593537196664648072115166627235613957434789162320569434031705796764941502212487106440887110411079180875931414135787082486749518251196692349001701992084436730297052144323286007377300523663252405116846997281807802127228788211716490110426025687852878739869575063099224334501586806097118966098016569667976566362044270403921197734565483015795075556968299274126476918340506986996130900223103770376058031866819773877863631065863172782942021101076492869907256828630833822266430426611334159374433080940028129313708318581831875687832800397015984100487835722513743808995363236705721062147182968776373651155559175921688422535149847892324449169232779001570701801483511771456162929121505845024921127188467626806260020368114506492673182672625445929877575745974362609269088286700343620299617903577439194686873650460681116172360778811383157140919408300810476953541014741138287880609195876650995691606940678673345395166261282608263956394368646170666160704817279754540322684984074269522779315192700042559912870748864048862787202479580762143475829740158877905196844823235276003090334874102315315739132967181155887410738808237022335729236878492697464283883457691003700273646829490937634862279882734895697969236344129278990358578391889548368750598537533186361421512524321287173366912436115513372136426010324050526384182279004472623997840909496694718794962434629049719366149333652313033605085532641284783993754508670313755125667753433271300135943883712581542824455031786344724476096065197031290580246311705775964782330534170385950978380024397342356986604759039842778920747240426644137012995687154584186944153875085437332528591756045400263140701965381201084070796306823513473648835784661564736284372137604590850322665558356606315140982790494056789744425031751067529867858137060670166862770333649052809941836264241186323269471914559863385584956999976854391062063551849573231684291685452166495076490887656352927970498641491370851818380609354805146925755418010244238900454374279988727067523494432659860945711195287738206888029660428057726880121840874423082264196865697139193436675917946020181701245868414086358087308116504047646636679591593528288787218442964587836726872014131806343620869793940325872737364764410890904053694466879513023854000744268152289950334854126793396770984141864822032460904311237584890721413882677627766507808153170455330055552417227903982177340191438604162637611809549587209462389277585222896901073163926719016922261735309810571287348359899505524481687896661737808)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [422944692818410696837807037846753085693622810382195639462268942370,422944691886548635860363817171420523524902204878558497014704519226,4381414278103865515269250315327190980708166601336533317727405996947515,232516303816508961660500705689954128717791301356161754040730881044333907064897,28383337868221973298501945585152995015164318731698223409698558186779228227,295013469470373315278420041,422944692818401709698417660426877216879858617515536176420356012106,1904774467699515351492820376844752474487795910360787621451277124613973818842462319,232516745797919056975264179261111223559798177076791472423340798045668691064972,2466271571725911845522662111374,1222349412990264302413970265600589005081914971075465042770848810490066740983752139536767760527,855683113623598707514694871448330447856923942883517424925153712793101212120539572617444531819963803941010,422944691886548635860363686502327011817315135249196069243168143529,2223440629659788651068029622548399866363096617424838278336318164730203450104461486,422944691886548635860363686500996810206448122210413659519668107448,422944692892006401028984156650797246306207694746456936439241160890,25476925075623961496402958776449211,1742366692500646246151107560498863147497661,422945697620492162918999674983029280556719800183579022370196601040,127827554245520008480075278932250792541824296237873878968528335768059913171019987116013790,28383418780972065749716896481503450120839921344447963502481247004208838908,147223281882307448539761385607980610458501143333277227970932558040970793117851684134893840,232516856225781613972660169128800554866017204365237952209353822304574001559839,1219692973178091674124320409110336139868483,232516303317698935467151860046443768489001462450305506124727954838271044794782,3464771154907071798632445337460975866320648603103879351256650437376465,15603949492860776642965780364583607443803242601889972560878935968429582334904071272959]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1812137200568779987730624348395523435102534644657443139994597089513210556030980657631554631320251757776647285845608521246671743556824422204455983008644053487659800110289191237013283733153312861737919701171532151169209878819491903917785614238318781793568691102912190487710083756558450285149628728385260791051689226942972528996579119201071443813685093812418567444221008959391649895692738735864152245518683501655948597660118323397768252334234035138765642422246717493899694048612288699855367329070894564551393260941669582326215943352674409554741893540069216980126331055365489306311917308099103558983685924196571449305590081820227611089074020945086431305972328215455792194397856056216079312212450901674528753381598106531422287987603109153503864415756686064383096015511477260632215791321481595311618762376035391191417021052577433294340755173044308005098111848826647460449949364608210613922135517575310120442204320048699925754906700582962040343415188815339065529085434851911190418209568806147834668304356076046808905167436826642113733966527922205719632610249206257719434245640849093595806354773788818742035477468052431869616318604703173609605480068644355485973194132072211005119720367125266534092861171599972202243160074204737709852471627129537719126903588088077494940689688678267835616961508821968324654374007621450993911466775569081739541579665845116139318521650833229698834638338966400656480617816074648202621763352223058307788921223220847987360148500071168145256670360202113086269701811768177265935144410695007880507722842406055744069056367181423605429888597104257711297719811449722319140813240440291604735447030886640842874773509534240613806948379324422210977534051000688708900341822706594177539786846158841250676910754000548740095442401340232503168821636822841446501165251497152843799242390831693138748887806949817345274060787847745555201403744385201439257408863148437219178847636509533428989552624862387706916117218812174156698116329857564742676708865915862214263032919246375184851803511486719240943717045408751650164879706472725850208156312840906590599570958732118765742290684336848554150260741286956851477235041045167170123977255485432997920107527667754098080601382214387223981556429874610235226706034446567503923877728497474356373637804468653930910668628952075176450644527069913200555654737689975342018702080630914883175568554067346673212552066394207104248814196974055857408028895784830386787717834605888257141009697313900164502977243333287734270300957260655170718245320323160073265156308826669238633415126074176723162153366103631765131705753735478978933847148073655021964089796151057712072427119247088959968164206274791172142994837153544565617684307789176329656991999837723508060724260801073977090323780420812846832117006154189109435285369988487507744223716030366552754979813339113759659620510347143131665089595113825287416165669792093825917616559444574418471374594034085781408882700351855592)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [422944692818410689164477421494408688590204616610920424509692361224,28383337807336295833374598820193628382179219167102293636909765103656548967,1904773556778589679343291446004953014004617767663259078491106300448766654384356013,1383056423088063537854579030901889157741385,28383337807337300194211103651074866600791101635306389434049865971898694630,1904778990827933784289634498921922511095299484559395445521832789899001085733813228,696981373615975762893822891500529850825712,1904773556778643600887152672629883178654321063495297797970687520250174670443035635,8578337480533230785185023677576490042633750069937212170693920164554853716440482006283452039347199]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 663139296354613525014120264395778922589287343893554296536011418332525525895655736037434100511672672188955543953875378169392303140696924074594974053034541661401964507043515075935799883499194430322540954140952366642195779448748783441396840842853564928256908565383968226513343224960150950610368967470861521028479567989036488224987170197687875113948238762345839118387648151350621633422019403001220202179733924641329139915789706876552592718784995373086578909965343397948827670912984691082426239981959260601766008926096849745337600245616507851284707018060531046101617032859092525664137762550188089552021401008123811502060914367435787336652606399463829296784242586784671509935352097958717275964522610827659626424665765912101195325673558785876342116360680879404118237999968780371395891385675628108841027323971482397374979839804465218084043314209037455825349862627890347070274929233977209096144998152153949019171169258691906919671102483449986923829569238106732060415879605571511930038457392134812984056082071063241111637173416030588024659601522403866920804504895588519143612736894225596627541519133901764887665671108324618710791805856509859050285698942445320124157709544760453198303201574387078405680863515960867646334324296415442319976745574798328166359385506255806739753731874220424125366947064357734661151106999448988912323840097754531862137315611635139866453367719223167139652366835005426772312621719222313230036946105091793948010849372497734365914806322004996086290066936362607715503951519108046832546401140999244893894903637026861357159878371794675851101053722640809563802183190478033505080593089349898539676888545963363299910289394577288765237574284597357980387262127332612134828250634731734614379757497701433270372238233551305060534151395283987775334081184620876870701205627875191271513033301461168949359889854563603599546343041107037366854764399953842403858585941544814137306778979915117658561539753327687629774271080798362323070393851278239322355542258077707566158106575494595985041338658667007505320914509532393290067355424927298561684052775950666250365990205240063630406321768213923879245660144878370530129098613761745238464028898719102080636739985274729827820968095530621081383283612384835430729842872047514647621484170443479483767067208813790864740084873580764642242654754858700412899921867022589009265857340593161578559362378695886839666971584516135578426564623546955723654085309940011096133742554229883194158099334998102055195777686253183597811856972981091338109446116032799794793869886405020737715762429535370078993962473093025927156368003707249252303225329431989527101913040249792912584073758223045175901686947624249849263806438981259289791130017156088679304949060720777562829270809680335233326649965897696290342573070604150341001866232654405677514393328944460)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3464762915934606424972485207543150911528100961970799496657234469764112,3783299521304600310704133356561,1222349412990264302413970265600589005081914961940366147492068148114768262694285030935545396245,43204778195978277726919076989583014936,3909590726132743199,232516303978299913682891352514942794879328597382729766491540717277635649911846,422944692891961495659980325636720127815324445575666969583798893608,83083889986636094340876362341111610411,51628990804603159560010301580832802985295869257456422331792432,220050179884031031414602801,31141382964436661779506,3464762925778450685824489826067516624791418106202549840660029217094719,1219687657563895478095173837044208116743233,9456506967462469570472675858800742197036497988,17526121473371511968435389931469894,28383337868226191608959813402251750628086303843041149115265836241818401866,15416493386689754228425211498806351,31437053287174132055120,28383337868226191608947840050043228603246008278157817512864201547791121500,3464762923367455030388409835672297170205008034149537793722866874629226,422944693063535143165389465669735188875574457767314259650341158117,422944693063535144626935840605975778694605121079341259326990761290,232516303964754110725379286282632184704712918332335120731673770909893691096487,232516303964806768879910714967487319002985933730942735870348401886880253001215]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 17588121817828620243535450242195246846096557121533329595618182261736534491082783602143602669648991022516826255382271153764041973408339525676676094283267839088399040422779739211845288205295207148372272224409061819363500479363468062866240821239472642249507378032895979740000213369311583018500063037185522842691198671525445976388820324657067726146307622922977425248704457849829333336193482346413904582496423544911512255347763682636422290236397581306323795119163762308695249886125460790591170701131820317472223300347334500260007798765843463364806541210815884867596488516630175323174641523778819222414615218696969710233348869956272364007003337728007594964562242471087711849886097489540994759216723007336117430926179645830400983706136200786562502332343065298054593032315025163314801672897249166043221690804256159024364066589024028905247548003340209661074506151170347885805946120919268028872910164542524986983838586643245885328820964584040492320829546796212105952345803682304878099881081766785661997025332512048457637331745345296461083515215183116638188122180876777363877013335484301305982941500912252194555336259905911979651737303209762893930724368820566900092378945563920242002512464415524817509137787644067962663102998683525059407035352106896495168869592446997973771269221038039721418594496731929339201312128765902165873819125094711595794033793779981223783251896274981512813359252154044150969110985493139676068388645992191502083248064652585284647776588839818323015169108807994454026578244475547372902212875676486830329196069825003842186865579379761597162668292268533639208844512895077645105455715212219313446415194416393633357640538066821940336436622299545471255636641608732147314584587063099804005129068776955587115381300472989467812914404870820957396108114251888240772206196305364869109675545602676630185456031330804345928731815268518593294344447627627749716191556390647439234775917202921261450427709357523383747655003827754761225418757536798042984032337062513586252216692311080697976320536937130512219332950897400239512601612995121954379529096022298880358277816661128828250770473992995832396366358312674553659913862540812054937395860592487833770756359693142513816773537234873991347382491513084699847722751515674030754139879674225803042600308192586608701829466611504137242796362185468219136768940434332620044446831036663139249803586088426675390166322957987486207812696955326174471293290697251881696492949067783471558222568248731252944098464412165112927666344657077428644321542531769114030538590311874986615955673453234010971716798230010118776883293891938206558302680152510379152715246723134591011258001371269206615228524317795090927402014737330430955671885677614295408794365396790364760303847380838127848761156198805950688331061839191527384147226583547250982368018411945292892309753492448457173128533626586676698622889094245103656736355686020)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [23042055352555132662802367977930246,422944693063535143165389465653119595489830163964556373033856450254,1904773562521638037296195199433458328309843347486973289650107627890982296553963226,32026826679974988857142,92815345858720035754372825989740611399568124821308,190000547799181244608175612055365450519896365333364598544733788461244814252509914073055100,166172485690398457189837073250744975229,28383337868221973151373387618095449278965844988620198161681440532553711526,8296868221127210221305996252956485734039830441,100622111677519474615363467704731725141112315891845569900002960442035956307740711817272832160057704364,15603905024176706702282356094026359652778787413745982783783077570601080818520422268849,232516856225834272127289671540864407245540402720497458696115955707810486861779,147223281882318308134365636956569424827988673444208270208337993575251658021483226751352794,2379065197594741617717309026400076414116450836001797842089260342911732113390485482,23042055352555870766752496714563563,232516856225835922653675500628174164656837879078247715725292440536090011025395,16718843527817021182257768816969265976085403111941642530368912454520315484330118047615607942169497305416711722713420586610539151751692287]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 76410033795224196658821594912463490350547295871115738028883037140108320628404195219395062769445399359957801634677773358862415734689012418036218479631653039247447924402753012256730500882515431774952352050222486255229241741751313827847450318820229177364450881752178168890808078087391501553576498294213713848441814373362907460618356939834734732224472212555442015637173613152115569243625397680203358300044488113030191606300164449646464966025540225900059075224815773415631683376354914785750289835947514232407890880584647506803182153388373718138203003563361649516928814524878247980701890669497450986020343473285273106910822000144874529901700941285531698849138300894435607070717246874183797510704674731677549285453242103993785817442624705224765014956797215958533865403539752354399990270229250415874501749508001353408168295030723265916524390103497303508956913011450456761048181377164658279365746732900972096354753617294589589475619253410777446327914204688926701638809068809206968964316715955865547722026123512335785608966206971033449058862182492041905126038866903322735954090584568071548706542297340098388768676461712983980342790012069144130721542681644210769469183191974397718952316168494364732748516010338924313291809429676448100526341493947395156437203571553909625710296692767209646856223224738139701264046373504453913708317776839035995325618858212201911130670909771941949975811472538149394795942848607428321571155579866431346652923175986705571311214301020454206208229422629204389942043977031760359521498567408790083277554382673785233725323482014389457483150603777722025879995249036972475157686748401359664921034284501910307176658163986237227208236833862571323073433012892437484517391695868128946334112270238922370377005844910591476703727003732443914336575930735646867581236744112323676704150875983817060632614669188335098252287984734604470293522944515719021695223510619560144933085180565894994981412161134681805659647661130506357776407261231180947006608211928901573244964712930805297397316396615832361335936254544478023654307134881950211075159392906058018057139771912149028744614799577204098361080841551096129516167910379675100811278562100498782434529952736558643404715359948436661658437338696151211233610124803574993449353746721886225484172655734095410114148516685270987862435490403116387028331975000452530037869437597047021168147927075362544641885410275343201380139560646482271337761125652013761997471236332504512970002902300576172927871729218231282967704144232914031209094450498443038175772113136465968610055178593475191237209578697426401677122468809008059492177365575278546833832105586188070360812656084768980788863598111366923040876947971357295470613090016579160298525469752458634836814208154467149344685611788829523113263483244930629085210043278760364967689261087889122293383098941723719917843658671470159494102149700994700281636)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3464762915934606424975042701587675246839013513758575555280109266976867,422945697620492162918999674983029361805266950367179744692184989947,5709671394050609829240537422749369347101999361,3464762923366940099914788279437621461811852552386088068319689644622085,3464762915934606424968099319816165865803718778985417390564305286381843,26861594224124881781013,12750720895822135836371502730275260273947894147521788742082319840476095326133274616595574562930966,3464762919952196737904404627588917691971722484184542051506158939586840,1219692976910381894847874308073195846811930,83085512609118574784699723400453341467,28383337807336295833338669627933992661038725594469737060626035957861630237,422944692401497069511325511528032043302543740456156711253152022814,3464762915934606424968100390268276928715998862365151207546659669819679,696982703573979837215684662028938452648225,2971255582984306988123725283620,3070196483124643542324197966120,422945898487747695292784117728290823271426578057900143722921640233,670533305214844579607684510103635529568060736543834412,23319278725499609596205,1388515571878800519791148287559465268494639,11329998256489571966452793968240343112089387315,25476509113260109115542214418546996,422944693088055071819243698294498324773630789533887441261718061365,23318432048769663942968,3464762915934606424968831319492903968420442374680525481854483206947144,28383337887968027839227859758668922118383280605139881127362079538451235206,232516303978294973954730209363710961249529066284756055857868383803822446657934,28383337887968027839227857931702520025465881590962119830646014039955522020,16950276014575580814778171478912274145905394149,15603942082165850747365655897325089223090399609843215501335726958345126831753297576447]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 664340065483446616219569388641653666838292626528271649360472818936461225542585942033254470300104868621997786335938134949771813938245718046281203729613222774793602306362694821387774937013273345556898959670466121811952994354498714169714215574606340100888242874497163363201432901258973593118602996055267337777649460005944078309152549644704695361672458775688291659477129872264164898249768138871037224257618345539763114405014824442525584271330644612722988061727162517417739458592696864438470790753124093441283096621606329699665365271060301176234819129131545056244205220386521050371692121437951719435935611369827053490827994818093126701730842265298647457589006275468956046071700388237279904123317666247662502355815655106671674825113798834113662079217598123572603260617932180718396612886466474076742122584659899512015272023645730532218118714075028584227534726656534955069659927017528325759251662082459884127761640386836763689028912971470588519686604538168450379253149173550677482734045775041585274441581811335492208539549365077850661365714966331710566784987886386527746250806122602604792291261669946113001067387559608513304575572967494503181623795301634965347420767319972466837707397233442997401117027432674125953303333250414719779955485293767807526560376394144159749100834849365068712881135971783859820138570571794354774339864066363697075585643926349363550359169197813507111649938214713872357735277536545069706111331607092467601674408183664500263810675879798766273241630740701153494898470076150788129318667682564850737107184844905251789791954406300137299386078119533841616808059149167662470268882270015395039677100277498967420239354637667834725630836776030772738217885311046673140173874782846039577532478331910983596989683145494463110422523027830989453075180846849939086926503857156930899472196583918302010394203161838664146775778303181164120674603648216620224404604124762888127507020994484683392385578371772009810738237227233583853572332620112740747983082433724869165072492740380660129070294842400387596106649522408524335600228454826540555530127009735677389621072805832420699020319579102882958070228328606934097577840465770089779280865015105142644554257289660160645667766097336036238756905304022813429669776694106401298247656518142932324171871493540152020709172279747337909633597930117387772454028125393529767317074419586385415150043133755382861889700603510704899251139363111488240229765395248645041761967699181176218391927608436463338474305932335004735764042226867430140839710111649900721986370591800917621808938805500856899102481540931354005251632469362433084783995857049048779540416687178175689494624743294718225050190144682252625933408677324259804138673279993947918156349293854498345561521239926649126266564854252342402205882933558586393821896617595298394441104869698410189412129305170033370377407608525547931030346108912082761070827165579575670599446899949832717)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422944691886548635860453041930286128957530009407623966094162576030,3464762915934606424970292821266363770952608930254203360379702352986783,310731423965038532850401952,232139881090491981160170145,281713662087026933195391650,422944692671267176383833805859582574267266926014756236252286993059,3464762924171316371376366640871219948594719367112780165904851000017572,34979134528229899420326,20203696699860567391509100359107239,10170087241720206099468037551102592767086215848,1904773561196340974095086711250064073013834233010008233444446527355388111417688745,232516745797884500173841952306333282023590814542887465471648689272215015703210,28383337881393442581148096610869811559101406844805544326706344783906783915,1206053125179862638340374032096689450041478873283179723585335676143463094331478375028782580396,1904773561196340959285545842478781616744441992395168295029505364052125070906016429,3464762915934606424968831319492903968420551313405015811153984714883758,1904773560864881888400828862985797133548435761904975125275938450794917948619145906,15603912439394650817526693981146996173824950238270977879272085257079542854130890359476,28383337879747937974849894639171215027002639067044879547210784051366380214,422945898487747695292784134080453870855904163318551814688098665144,232516304018746416304742602765136962577941966789834119942055170410470393692862,232516414514104286064366047384659950874150736044440337668042699084153796608744,422944691886560608848267300298850191759111472713079639398815810403,301058836456188619644519268,3464762919952196737904404538233488403058629520861168549114220504859531,51628990807584986982125993609267127560266008185323895953212405,33832327020620519869034866661999606,1047160338922045371570987358070936489342124786537614390222926724796156792581162721560570414075,258615344485521197302145624529637164731684932657707370407998921488248769304134387696893080610348960160139247546573164065688830975]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 53984923219010970058600876387797464252612157254073625338256587302121929974202544114006781524164358884358982799851179655521732988306242127547765412741050943392081157686508642137708798999994391309624006650872712157065570461155630686689231356880071629432886765112140008479085782959660741021349683280872167215922101429598283289303161884708847950322127221540146828038286781598244675325361264752956130696962792284320449148348032654482723046801146722565185587255060152028742803992645517241487965647633666390986299916961611113402816085262947286153204252199295632505006075781710704363475940563086809555924398864838983089629166922753038165830570514462539294345387918399919839721969269980749526567948249655670175783283393395556966372387629143358813311226156675622370718674161146369209462694307627412777398182063184238301579220997831389695912121560336360997110397527284083503288500568614902315575445725072995189626609497235381353621721056091558675272414393989232412563154716492507904736782358195440001576106965375905916500677443345646348636881796758654582669690648191111806547347985705440735623135780265531010125719807918832035567817460453881445103457569915591776552980770802736479559460423211823576345358806433188710773872216447231797321148556820212848137951684760298939085125524185410221425610087796048635836243589919336768312386301489585568956948143601282218294087626801679923276597207368085271220538541434770430424329610366251009489585527961494573893943235813184138093523955956540449371754290147732782967119272187410840170196920442679274058731905505458663562327009892651881818372499185378087262162764725689204185445645936324975613113604045262385806710977895075661027901957117936291990638963216163696628472340667144226341822353368150318911306007432461568367256967494481381064094626286368821781048298861109009079656842791065284938109358230057485756919461417263815228156855837030119728561380462710286846779418772749693896066926375887055133065507058164213067686613542318948993018401055647432797263541987125474015847626413615079170002470514120139509302523834963456203782906899039962764757751774038458274914643457174378793439873930584872231881246377322303468951858620908573335541794637620510932941638876111006184885068395389204425081944811975751592896186060911466707255843064660863941632563123641967050275877921021498507646367307426750507246960618698834515527247992791166028854181926808323449819626005138338332935353401312758437802402023805562699121018462802985689058809726550818660250000378679707925630431515031091107770914994074549448652147374004032274823224504266172758080279490712028571801366869681282418666622038606583600184479459967754761024390761100749767855286491457045227287340003193102574623025911389653054422674451952148479560419828454572909997378833609198717480831756040100893825486724021374207638580453141693009613163411245703473355256095899594918160257316328926240317284782778148154723582223643724668273297740)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [51628990708807206525923301574828781457270298932936479588926688,422945697620492162918999674983029280626102471708345535502991934690,28383337840248395676912881977208736997856292846721762153867819445128054147,422944691886548635860631447908491671080596393517268396009602336132,232516304045633951731241120955869446586410341689628769149078540343414457550298,1219673034758154900386226851984636430271963,15603905025984632422048785289401810255872235905725056298973036019962610300011374626303]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1012631244448695119480881456094243301565575219571178501867837630272103216429016182841939285895910296386579678197408878922841934186390633699192056554644147638118479317647798010912533194164856459806922640741857792087127643104591893457118908841130007406644586050029729958144675552585430093769446059343455114752105168940208032366193035470288399093966711710365326116244778270147061297275145793118739390992353209194818759114125657222851693325787948404793904090864739478388253343952385361072578341310160584751349664902489089356132386198080446573821997649487225639475631165108745964026067751284976042945506160377881493409642251499592015804722508032447154492565405016097325250271241267071399683318935184332092803082133861350869865131037938590475980962825503472949814863756816967207369309963780660458983604406243912077111821079691306972876588095565569102060289902180926329963807258399224777508999234137931196921506639476412723046202245738273584206091151709716791450057287073195033065870634997842942479321573481182316271358176291866539306788304349596406536878776659473631531742499121949486143872368336526571926618569560929485267015862508371361252763541683844676487938037769499479890189922540896595584408348830260453507780377674762807101693846080681366966851033389108694374373828284912572832786589732186011992903638560132543274578062212350217249230293619177584171524202692739655857799401893862487863320682864617885667632977945915294386296122560471450624313346171613221437003724653981634861863587319597648768277771271674480103126668427157223028049615479090834204951609813763043399785731874468695717886577012068908898371832491213931754510036860693852628025039823417345077214272867191889800409785436524839155750283195432985366011423091919540142936231657853941010065422171349796760253198985109283772850040806816870578949494075340542718804419031661965148588920800972182766348462974874991169845749950510555028082448086713931306856928619439633065866443699891116520986815717658603004828499502717625436693032295275927623156002215090936074518151510009023208226631995876342713970650437594619078735375712436865421505780767912676876014756831289567994527319218972611824943064054286793221791297306819219354042123928444201971873238028539409164294639012521670156509232263686661067797785475597248565126973000483495350380830915607787547991065175458565456618467770657840475637932998092434382489780688323499604621839867728960589749032342031544205087665634902950903770209275766229114945174311778492045305549742602016177588946065382542987266915020436411677301806701367290701867450641819960224147570511085144903639213361601195683515548866387517085681621427660264218877322601988626659405419973210151684111184045931643104831034151173443524381745559696511155865268196938092336836084788876486117377859656486728099328113934178199305456356)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [6302367029883692202871496774271091486483190787711972591321]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 218 s27 17920 (Replay.Compact.unpack 218 17920 14240329456307238302009200843619501612924305561544508825554741633039202311838010026938022952151795875439283353539349520442795556214920577545388104459458941557688738404690685888745835791574236684171752303539814341161569117557992034428854856194538464638345540788706491368263658886473412298591591439480715598170363117962125873571551307593817553531042064319788762880189767757758933372406089969432924109757327605046518869332564569216608590588797649708143200397776818901890287720386296120825006574161860220629076992847809746497149202658341078224752529865117693874822771531030541071640009122692398029174178210887041160202394916126361041482000342578269671583421494600819754009591500313749310565034351767517709931357537711575972953309103020502498497906090616134848829578671959463267320524973171020705096042989093020846761968054118680786101133772048443054486773687980827992700040424590644210609518837282562893168072373248242357806369172010068332080257486050441812381028610226643548172000045822923747692803919114321335404849082810388531227187168604783369806123559015752361813189144988681249400672050998707222442783643584623467352727192864613428375396825889037698598873864221341523444880921823319228425959341494228)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 232488804171798923630174915046479409936346908915021584246028431782360121344000 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18137
  rw [show get s28 18137 = 232488804171798923630174915046479409936346908915021584246028431782360121344000 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have bit12 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (232488804171798923630174915046479409936346908915021584246028431782360121344000 : Nat).testBit i → i=29 ∨ i=41 ∨ i=45 ∨ i=56 ∨ i=65 ∨ i=120 ∨ i=125 ∨ i=128 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=249 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (232488804171798923630174915046479409936346908915021584246028431782360121344000 : Nat) < 2^k := lt_of_lt_of_le (show (232488804171798923630174915046479409936346908915021584246028431782360121344000 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (232488804171798923630174915046479409936346908915021584246028431782360121344000 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=45 ∨ i.val=56 ∨ i.val=65 ∨ i.val=120 ∨ i.val=125 ∨ i.val=128 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=249 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
