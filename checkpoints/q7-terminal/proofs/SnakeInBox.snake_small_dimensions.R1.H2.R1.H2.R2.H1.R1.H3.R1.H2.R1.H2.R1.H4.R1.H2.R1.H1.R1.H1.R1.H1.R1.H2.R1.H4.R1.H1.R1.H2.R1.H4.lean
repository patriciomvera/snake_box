import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81367350284299,310099059052556,327691245096973,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,59379802542103,340888606314520,464034445496345,393666775060506,464035519238171,94567933251613,94568470122526,367281180872735,393669459939360,376077810765857,499224186818594,57720213540,62015180837,62015639590,62013018151,195734815412265,230921334984746,195732665831467,459649822396460,512426380529709,442056560644142,477244156055599,512428528144432,512426378563633,28725579826,398961164933269543421546548,58794086453,63089053750,55033827383,63089512504,63086891065,34536232497912903700539,204530908565564,239714206650429,239718501879870,239714204815423,459650896138304,486040249208897,521224621297730,459650894303299,486039175204932,450852653797445,521227842523206,486039173369927,521223545458760,25503961162,29798928460,21206896718,32174977212080062009423,208931102888016,195736424386641,208930563919954,472846644777043,490439904563284,208932176760917,204533591281750,208931637792855,490441517404248,486042933760089,486042931925082,490440978436187,481642737930332,552013629591645,244119770468446,230925091967071,244119231500384,525629111111778,512434432610403,525628574109796,525628572143717,543220758188134,244120844341351,239722258862184,244120305373289,525630184984682,521231599505515,525629647851628,552019000922221,525629646016622,516831405510767,31947657328,33021399153,31410196594,31408623731,33021464692,31946543222,31945494647,33020809336,33020285049,33019236474,26576785531,22281818236,66311590013,67385331838,65774129279,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67384217735,67383169160,60941766793,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,274909317206159,274909316681872,556419732115601,547622564827282,547622564302995,556418657849492,556418657325205,538822176313494,279308438048919,266113761120408,266113760596121,266113759547546,279307900653723,279307900129436,279307899080861,261711418069150,261707123101855,560817778692256,547623101763745,547623101239458,560817241297059,560817240772772,279309511921829,274910928015526,274910927491239,274910926442664,279308972953769,270508584964266,270504289996971,560818852565164,556420268658861,556420268134574,556420267085999,560818315169968,560818314645681,560818313597106,552017925607603,552013630640308,30507002302834934255472677865918647,379611858025047785011482809,35421856170492501987515,35421892403824187412670,374784418815867902207692993,295012731564574974149791939,24015403061363887770891570612670660,25962752079892577412441269565657286,27451673835331179581641,25962752021863695240977312612389066,311907879299243541086212300,23909610725211147210957,2416152783,4026765521,6174249170,10469216467,36780085461,38390698199,40538181849,44833149147,3490025693,4026896607,11543089377,37853958371,38390829285,41612054759,45907022057,129757137703146,120959970414827,120959969890540,129756063437037,129756062912750,411265404080367,411265403556080,33650680691584670011633,31289353326164871090418,33650536567599693697267,33650680682787769553140,33650680691583862575349,394124871286943072905269494,33945864629959086248183,186939257491704,472847183614201,481643276636410,481643813507324,472846644646141,222127925072126,508035851194623,516831944216832,503637265715457,508035312226563,516831405248772,2525699939344351588937154498821,2476167837747515523381427867911,110874169608,86178107657,37635807919851809476875,379619974628471217820340493,2079954478262363281442927644942,3179184782133857213496648732945,3109892780192054758674024435986,111947911444,110876397846,114094936343,461828554846805744978694425,473913975381508598435877146,494455678061052546466844956,2535607095586705494856107430173,2367220645020199975997378335007,2060145022143449308805405741344,2476152119350389026210031046946,116243075363,291385511383846930658562341,36750364204313750999335,20771653705709708026163038458679592,461828554846805749273661738,295010370147117758516138284,2228553225847193157073919119662,3268312835528038054057002471728,291386101679666085457367346,126291426936989628764777006963582243125,84567363895,116242747705,102286266682,113023684923,110874038589,101210362174,308311653576219430940381504,1709784646780773366659653855012440492937538,102284431683,3773395991840173693419877044548,696981374102783336584288512231770890441029,113021522246,83493359943,110337495368,696979375635865440794415236090395668844874,478750269027835068952154443,3723878398533872666537954611532,3819501137640591694,3070237586602510439716137668943,2535609512110016986025940717906,2198811231504886504404969623891,113022505300,2535609513438380717716632736085,37783417958417406103895,3783299521305122794240196153688,170161387127468202615645079795671437662,20771653705709708188292620749050210,67797605706495997883648211980384342374,3070244840157428127491185906023,302266286590364541470970217,1992894264339822927009259099388007521128813,24015571433298488652639064568369518,696982703330561207784734676854433046139249,302266581756288517379789170,170161387157184808187556202357419348348,461828407236833154376339837,3763492480381354750471275680126,111948763519,301056475002715806500065665,309522645611327497235796355,309522645665370692764242308,2535609513290716715134036709768,37783526058004213338506,111950074251,3783299521305122734857978089870,114095002000,2674044785940832235261180187026,284125610047548079492993428,295012731672674566863458709,3723878399419406515654096589206,1881880445346907620353327534487,101211345304,46773449806549502104435078530350984275945695023517,1733320387077744279796490441119,2535609513438380752900200042913,297430878405763610013012386,2535592586705838537843216519587,2535609513438380695726400180645,25962752021863695295038104622502310,309522645611292299977789864,1733320387077744297390018793897,114094805418,696981374102783336584288512231770889916844,302266581756288516842918317,555392668548685884668290331002590109766063,33650104160455031427505,25475914766626949163754738743677363,25151356598886822673028004585443764,25151386309447765522154602164425141,23041728504950476403144989771960759,29856974740725743986936139547644344,25151356598886822673028006196384185,308312391481982579375968698,86177976763,3080073407070967122474071757244,70456386216624323759461067773664432576,30506011840789780536712606355067329,111946928578,461828554846790351815905732,24177890131257704209623073411109318,30992789678531565930457468298039752,479948568225676996370371018,4288379048182891887777912721867,101210689997,479958604479581744309408207,400169500385016218778800592,70457359891139638563532955323616924115,110873776596,268405146651463656569278934,14006076773995675188055228005373995211708666327,3733781910583005487027845075416,24015403004544226530929624579445210,25475914766627096899847914417197531,696982703574227489305465605738508566008284,3783298311493697204734609822176,25151356598886822673028008880935393,114097164770,2047375332365407694500056957029573159162339,253228318989209752806616308309103350249,696978715322273227601225813210044405649898,691534197451419366315262964140858274222572,2535607095586705468456820969965,195868859424670205243167214,3723877189608053071699988222447,27585315141253940271372237661835761,3723878398533908723922275439091,30830530399284500837703066202313204,3723878398533908688737902825974,25151356598886822673028008880935415,25151356598887265412911171535933944,268405146651490075718423033,116242878970,3763492480676610742045980365307,30992789678531565786230128157102589,3773388737842498116878146015742,25475914766627096899847910121705983]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3300549051194449888940709091609453800977557228434881993891698500788877975655130883342891538910087415857407940985468035282327794514893306809329429423076064086658509879049524419030887621334131364318332475353079148479298519896325864522719994247262025755009891028588196170472552815801210883390427355992475100741322175092904671205308861738584519857557292881786101265027796222207388305220352358104692436395947870427713865250616774034729294535265078927046071473111745559774652622129770325637843694227635095679350981766241468160996636929931235622262825564637876680121706835888816911349135282828108989046011635035177830266891035892042290528033073137170396222249279770685860114852992313729812886159915899534590076859471017140157643204547241835283723114358034049088507932828606807008292678624272072609211623714621428103082146523707736757623821813626058337325868541683467072230048059092151474228404066054484570603103781908412719192188942102697694751161596757026605720482759020256343182023751870837895509953729100012697054885177461363665673439126320337717185933590050772538093930788554833193349995704520634917576422293742415019486804348970612727680908419391958552317354105435454528565429452669754745469632104127276210101120542575553384657513747151481661475099845809837507959599023183973435944406566097961574145487710622799782537564385083458120486697948244530093757496622785153448573082243789692789431686453921108828460413704224309524608637108014351691270293834218819352099451882602216888054672580600545859226090962883015182853860091903439882674073204329797855108226468099392685624800701635289911651706189909773183208074072537808988271638612006833850151903494699145455888970365833154770149574078163781469412091087137150948049057326949602393573952791227928587773973223151118184141292080826771611970329154818032941988416374637675363687568321593114209554961163878472818949180739511026066112874471623132595305392699025566256002897510149501961983374938972579677676263392097318069477805081978890400250405924947292571171259559594457421679375743490497550004686609869169146792221047322135971378328716988658748798473948587501669599082102968508690542300959503066811357028800968198313359838102349699458448454756967572660003749157332924238035723225274199590827918301762313960931141238572150146844252414229982801249493718255638763253723272131574428542590222972251180078975536946279286240857554965638799755833165200406388854211666991090046270927763561833940790947277274208246218752304143505048599002227148629946438571286278332161625369201418147084152969940947786233684211291503784164223077486487392218298379784235577242579241700211313259559983507485882366818915007963753666268456624283056557736891876996908486271810077177091545854937380578768679978770305942116225420080034588533918023449253907251844298077791125544117075292416227854608897836762964558863471521826831345182366993949365858795172484309028289000255648722424363873230766463491596416960853005386192318777269741354103269799295261547025588876529730078152561506253129817007933989704842166851019604230160937233973421819617101877247411909965155294897604805461591196188983983524680962811882700784294961531192850879334472759513746085615325098753266877543272617383335196472093262791509496459130898902583211383856268158198769730138677643625498174551355189123756811317737433318376832956840505416564931169094080096163957858544795015823137575759993448496144025365307256982308558757924691538128474023087386158687287839157592154462202345115786942709934067184303595198231433178645038197946640890976003452324607301271218675764208046196841088575992917330528985429757413466376614823903672946823749031253071098875003346430820967107325232720203912642370006430740509695092666143567650465750341447345887137186552972497060791086553436750571532122899356661741498150240711705809645203129560165066973732467097639502213700173329259656156701051406029718025209103296036794276588437979975252777370909163206579880370227600218015903061967464826724405461597960625104502908040842748166496235083818493154708020497325985389453913823356949491713224698367448889564574468382363388276355155856913003910766605766752548940932929222322667830535356233574912668736504938495339184794415093889615145663771333644885628272133918578683608933445650306167061534989622529342947607986555340462400425708384415754122533321880320230821890)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [85080734083956028483959120700346536450,253892933046530587658666959617190629891,102821302788,696979375635865440794415236090395400507910,2080014525801965732134944946546010033033736,3763492480381408725488492253705,30507002302834934255441878655406602,25962752021863695313052498299490827,22717170344465971189690463112794645,3763492480381300654490599133718,3763492480381300654491941310999,30506011840789780536712618435154456,111947452953,113021063706,374776154674522877107835421,3070166259093691429063660081694,67798417171261757632956485501488140835,127895220370994013727906730510039206600894300590630,33650104151658132509224,2476177510334501825987165655593,3723878398533818651929728487980,114094019117,113020539438,461828554846790343225610800,309522350535497504375312945,3070233959825105641224507953714,696967412583903376551116235834102146798132,24015571418791378817272311907095094,3723878399419406482655862362679,251480184924657299323392568,25151356598887265412911167240442425,2773151323824055724554484060730,3723985992931854458917058515516,3080149569840360739476367479357,25962752021863695313052503131984446,2535607095586795566837647446591,388084079850297972158829120,3070273863969513885511768937025,305895129976429694563029571,163514598081719703039442596497687450182,305893801864919384413311560,111949288009,3624823851101936661010415194698,297428516934256594264887901,696981374102783355927101626065837685215839,83086648750900355681845256572353122913,374784271350003903954096739,9612955464063916838501131592525276676139279777032563298925,3723878399124258614864468775536,3783299521305122770042350178929,99063206524,454574999821002989960434303,379620269776376397172642433,26043881735241000870702729293337224,84415795418924466409405199440967668362,696978714916565614411619260651752140182164,295011108088938300936131232,127895220419994674564521869248765150071068923040417,35420667275173707649699,5709671415984737790900041143976249049563828904,383168100815253521239532163320635263188547134939370153,4540129834176254635,23909772878986988360364,32321614270791040504494,25962752021863695295038104890938031,37191986873674107359921,24339961183164980600127593654915762,25962752079892577412450068075025075,37486702611429177889461,470287197922664710911759031,459410703171527897864082105,295012731564574974148907707,25962752021863695313052498836492988,25962752021863695295038104085500605,696982703330719667736835830295285886096062,680637185043761743939122031412482794525375,30506011840789780536690616122512064,3773396000105323967916474634945,696981374021653709050014098948264025002690,25962752094399687247816819125555908,374785156793719442012574406,2466254643221779512487256396487,468280382616925646485327670351186534470345,2515763782460643922598067573451,2515784337298990773604500247244,2377097571032919189162559148749,2515783127635229228480132158158,2377133843235266637691430245071,301058983453607876630287056,308312538371295651678524113,278084522940494462989243090,2387030109256473998780303807187,170161387157173928150219480681946944212,1393962083348219515827364025311779136082645,20528145916782370275926006886568666,170161387157173929478096823612882948827,3644650234838908650420291539677,85080734133499024581226028607584113384,30108185147923100734185,32173968282603196322538,32174472685761461818091,26861594246142497985260,34535439789602838221549,27451890065298370401006,34535655962384952005359,29517817271173190390512,31584104809011551474417,30108185147923906335474,31584104822205691007731,33945288085635041661684,360275538129070279925764853,442483380261475680100225782,336094069753274360757031671,319167042135229309839872760,442485446314837330271343353,423138205676134613663027962,272040779628476411782599419,1238086331854510674207962862332,3070237586602564485112031548157,3783298311641415378067089462014,35049271596843900279592537636475647,67796956609947007405797159546214552320,493256788495342665231176449,4090272371908672979719595070211,4248692427096181505826641580805,4248709354123799555275068379911,4248740792394188442878695838473,105507099402,475112864947218479671546636,475123491568991181428036366,106577564431,106578023184,107654648593,484794307758040261008233235,484794898125908214825685781,489630601404366731524510487,109799248664,109799904025,282920816586820938068792090,282920816586820935921308443,282920816586820932163212060,282920816586820940216275741,282920816586820934310695710,282920816586820934847566623,282920816586820942363759392,2317687329479237166440948110113,2317687330660261145925316645666,2515777080644479539525304587043,2317687329479345266027755344676,34536232493508411921189,2377127796244516948732844577574,2317687329479237162042901533479,2317687329479237118062435767080,30255578934535570723625,34682797512225863111466,4863953572553265965,26566446318966466548528,309522645737428285192540978,39845561740338169025332,20284796639806441709950702827737912,423138205676125801732084537,10385851577797746913249660234961723,9817716331555491812103613364081470,4169536812676645655879899419455,276876482852898319552910144,166173459780896683451945461498086232897,278084522940494471847613250,295012731618624756815860547,3070237586602510439716138193732,3070237586602564485112032072517,388084079742198385351594822,3819512132756706120,37488252071820866032458,2317670402009005334650303419211,388083340809480362934342478,256319725251937743998358352,2228560484715800079741590737745,155537688445777277236280410644284052307,32174472685761461916500,2416735833167915194939288752981,696978715322273227600782983254887592301399,37044413121220783444824,155536227735912143688523780867978040156,1782841615721532024067781432157,308313128739163604153668447,308312391481982578569745248,25714074061436107202803846986957597057714872580374637488313204,13827670812407430321789372811158974516642255733,32764300128355721909111,3723878398533314149815147074424,3070273862641348312204681220985,264782796933714012697236348,308303831273901288814613373,2466254644403037725323146433407,696981374102783355927101626065837685740416,2228558066273847025726294823809,304675870953345364148523906,25151386309447765522154606459917187,28883300214535773545715035251446661,443691420259010822885675910,3138925056328095945158977101855343988027376658211865432983,229723652998950395410486168,2387020430027524740010880537497,24339961177118137820708011818652571,2416730997464582686614689026972,3842681951956134581177951196061,3109856503562975099224920593310,2535592584787124932813792482207,217630557141349665961808802,27599572119661793907621,24340585098897937652366560977261480,23041728506159402222755218484007849,3921925832277013384419533460395,286549955535151035076711341,37783490024808610927535,299847992139194520522986416,291384330431863434924004273,3109858921414632362678089487283,83086567542033778560863185592665510840,309522645611320897482625978,287759176754973586400646075,287759176754980183470412732,4107742508908417981,18662045389796671364346974037480382,2535609513438380746313332134849,45677323562231731524274072920384882694458347557826,37045314008291889779652,2238421686427551918456736682949,5397357526730481009848130093306693315467613128,2535592584787124932802786137033,309522645467177112707240906,144902403769621935339899124595428037606,15173025213057470253266557074019305,36455018197933184127979,2228552013231916634714707071980,25962752021863695313052503131853807,3179184781248089192591434486768,2159214076980476694651882574833,32764840562511371801591,297428959638095568348845050,696982703574217583366856150860193460917243,691527550581283592275330232285536529093631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 785062685744074672088221351121894719479280548860089602698681406766916727083431146676162925155952115694835200163336251501175133915034161882505652293495082178355461495086663151636180503522551682566281972386268191119683973911276434250079672161990527991396239588140124839869034922275501309498173908445456354760287590200283369069532653748270593509514959821924705797866221696067849008161053372547386120092552319310065125904617070506766913868341135967679565177561915899636131657422457885025992673348463548857826817551829914024653549454513259962596958849418258735343708257187585592413134316089999867036181909780907276950511851960623311376610529988502356150406563898220407061419102513377250255112328827442667643048697141060879963385483937913058541619444744453227563640994363834517525032621722622623287913073695962594658928461193999003718012293269715507406012108681286438945089363393818879716147413629369849115937586419293142126135364920251553572756410075325701677260227613142171491229734678377441504577592762235368479153367710920417799887225054161886772673171279331320214243822057075836032490299713619132167753466409447065291257406029103585258826453234783304843094608773314007816600265997060095993581923282720682159417787386572851627977907455695602385153958975885764711649281317462357576683322100027843911179952454159176038170608244702400675728209108107416117471090367122575716660117986117338633985172922533374250167827357897313957285053954114129826703572176686783121331846610840740126773224729171761829416663833838988593253346842229849459391880149031419334618521403119473858830075399211116300790687391867260921305013801112893099793168819606620598062972161629911200080378248253968789861941332670578799664823357682728638830811061453973495956980771260001476792293503051353790057090666484271973419839425113038739976754412947889821197533138279164035426425276229837893896954115875813040476168343886587060518307951069736530286729215287851840702784751403048087098675771487499876345873423431039685656400754040731851006714546076688225489125292616746971679936710640427335686098211116251486460566055415762568065505881845782009658671917887537467650512795512846041185114579470058707533089774441840454305222064995454323429012925070835875033501900264936395326504732179343408041285667604511267020098191593267013913674468182146986932309987808350716358926850460485788109650208488614447126273044464728130619061731445387376570302582724411861121020838201823745428259378240903747928672187449167444388515797674710453623562866566547129560764176247272011685054470543578573274900472519348816793251191764939483915483183676771834805834889765717411714125512668196205544645691277540494919451623059558527198388368866487400362144094997909847605176252837490828760572690356876804519442826334183449376482648232320582021284775253653428472354427583034833986846776878485148068257023349924646893440812780203339639043975042404484110086987206126945210458032387544852735698755946587354196265088070211441055587734915332628180375356855855322472998944005114514198230101727931755795740770543652978840798056569523589296700699588789516022451601321217680466457228696577135056267622477496133256957873916185208017025565758626400070927074367431272515363233505281839629354551637174853502209947837770796495336475913614136484001394185236487617414964818915759507243622094819370376717359784083986011382179830140720934503945299260926541457828410320483663888936666441009289620732995645581980441952406486978232892209642423839973445338379177380340688763709222514212906360821845007969718372468801477254756081332706630128307896039670949636075103776740828844061072344836060217201595632555693698503736046981468734769259867828996696165773585715855700511282727429040040270941430389422115709879663807661024121019859415999397601733199867530157610959339157020934064222226804830353277036984735329160021718)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5665069925588325581724286560884501049091494929,11240887867063642683024572968519548056114762779,1372184672503469469728330842999769879417884,628608254103506612568437919512816461300472569293975172124856488993,309522645467170511610942498,309522645467163914541175843,696978715322273238481558189741706977776677,25151356650877569018342764038394918,309522645683378491520422951,3109856503562993133419739550760,193451598171349688572154921,3783299521305176813237878625322,28042438110221288936492,1372175367907459352772892260992396011901997,227305653569584767202825263,272040040677724198036313136,309518217924302838732723250,1361289658887129437629985902476271889814582,2347411190672137388032001709111,290167581445112009000784952,309522645467177111901934649,33208084954392925541435,67797605706495997293460516603259196477,309518217960358055976408126,309518217906306064357266496,461828554846816746537980994,30506001937269466199600823354561603,62276107467147748232643990811998510291053158996045869745509450,2535602256193645803445099729996,309522350427382521721099341,305895130084535885419648082,26566230119793120908371,189996297988657785306537527243420851053681724258208055375643836509208057149078835269768295,305895277640419090263315562,170161711675732422870376417535500096620,3723878398533602380191299310808,3892234614885201898028365321434,25962752060549764298607203038565598,273244834714925284021343455,309522350517465500525958380,3763488853161210035830299432174,2278081712621303637556715984111,1393956101173092447338212539652073831666931,2466267943767591063765951059189,1393949454384046702457887056098010072749302,17525824341162468728607610947966201,261155133526676654541411579,74445774203715787254945616538280203516,170161387157184803169375213388746593533,3783433726238289540885537297663,23909772878988867474688,5709671416650001301324402345147877736311985409,374785156793719442013099267,2535592586410672580881959851268,83086648750881012868731422505558349062,3070240004454149668973682398471,3723877189608053051911195858185,24339485793635942417321298967958794,309520579431796873013662988,290175846811524091260212494,577178715886279451109385750502753301632272,696981374102832885625458337764288428250385,3723874771756359709085888976148,4090296552196204942345491911957,229723357652873638582654235,32617194543530491057436,170161711735163211440048912316520600863,3070233959825051595825124316448,395860426495267,1782829525430318214067821090085,217632326569434120623265062,3763492480381156539303864472871,309522350373323924439930154,2535609513438380704522493203755,2416735833167915194939288622385,305895130138592277502956850,2535609513438380717724418381107,2535607094700991517154474825012,1393954107331098769964994128314172949796154,2535609512847994848568916415804,11151712112846314364934975364545932863846323522,28272963879486593128389093977251664324572243139910754514413931818585593202,25962128096456822802569696576968051,33132372707854409372616403268907101651702196853080693742291670189237015937,25151445730569651220407801617880450,766340221518588998676031550630814021059217872490468747,23041728506159402168703226862933389,170161387038312338023610018908561216910,766340586893998336057467046665821031996842455261123987,2535592584787124941598610724245,2535592584787088910602568504726,155537363828188414190911622001773385112,1897366487865378168081420001756684478778155443011296720823582599133709516034446798,159158978877400318667769615381829433077922214498371200783952135604085112648084294617306579,25256592965422343300132606347546795172115427389360818867691866582467318259020020487665,2476149696628070683185024570867,256318840006457571466679796,305892768721132862574302710,1633506907816785257161012505379085090723321,1546362717491944178745961804127869239858683,577170737840917731581893421520862388098557,20609315194673793589839935652697598,79734674943]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5994322784966537044695497922492926940418694316175217676236024777835505143246918034509638738017979172436662579420827597287824568807787177562699361500569003489578509814545673382573171499220154071832835954906652021860087613193102771443234506929852512029683518608351157244761981670583735151967467307042188796289671771397890263910320114809547593000555016387538240967478904744799806334280731637201616462319686519474388174469055717781667543978313491195747012138181341514533039160697295417998079831757715959044364459452083246787883027354815571661908675478277603463274287616415901481235457634117843806979900256043541621637421333252990463907776394403130615338615744890402559314678617344103161748016920123757361918031886042860372879357974189069424330451749970680627337164877239387818659066026707158047619958552828082431381257182568660769032025175830328735449722265587780102551497115160718721609103378836710414700693189676429202758398270800337635221480927423508494188209873561166864039302967761827274155877483697647853512943436893694366026015388947326487597549803209044819792578545363756800528967486226324459617940110929481092915007379204472058110744143691673845725130811249476725251956702889684653564024962977955528528160881666434279998133231305514161289123909872512097186069349566474293901202018618955862752457063477896563034141240535142983592308758665933566359026144154173652748319426893611455205616163343042907966032121110472898474919298258035221856953942273625561354273369769495950760047416135267024408271615258619356379559029881655409739636994078226214549827909037230392123794354950728241848979112482711315853951275936539884565757798135223847123303083833721899410695287499505549507517111669805766118250387055428279994670106503983144366973777734252771690244479629952767028428485819993366113034245801234661331977778950299434976025180037375243947477093149153352842467359652802841007718278426059291956996659240597467121272626165752507340434067726423870112489127720224955094018583586755226831759393829996028034166354434704399141550531049519169215761902948285888400217371199932068781181565062880882204791447288175130610646672377380433660298580202681669998299280524402043415642464261559845491512568904288940611699076053256643940986047777012878360651166921427576771758214732593798747209309439030644896079733404717657500872998787227331622070227613271091545758564671310718695203207731941634317619268445037770227501650606367758587244054986019471470525026795647892738862525986800053639304530913736624147090614937550098157266954118070358274366946186136132037566464578802620411479274670631653019483107515589144241570970407795470130135993384298271738851493113166231862174191605885657574475169377487006202242571007860064883993399476189963344969279666891519653287259013105830390933350401272103598170208658855557695821795612355161713817381421303005492470883172282080773119034943448748069855728233192090030747015070693371165197970770405754273935822513661110217353562199103847700792585088166374839456473380717102641766801680453013918745787741672271711778638224062039796006531444183142781086286900043242233239652749569079204798390841175023290524439412473187684750599648675984544824855444420756340085615849591510525430208)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28272963879486593128389093977251664324574677029063192714864805488739915515,302264220284781517201020668,1361286335654841096518058145635651657799423,327633951208138468296431360,20609434034498828371751686515595013,25962742176372263129407868882032391,2535607095438789189509510108936,2099763938661282206735015778058,302259497323715728765458188,272040631477986096472168209,11419364598742845947864640156965135931535922964,2466258269556516533790123366166,309522350373304133230171927,302267762492004611255801624,275661652363574724636481305,2515783127635283271675660605210,718433657341229006252392696941217258831015038464694044,85080490189924980418096507144166086429,13827159004460654736820486876101890863656539935,3070232750899231981198634161954,11419337390112089970742926973289785368730277670,1272149491666300458289085926913464087531104615779211051,3070166259093691409269766526764,1252388663023489107927883102951678899001134,253903156500146004018602565334529087283,74445774203715786664649797383481399095,7871280268180495839052870839794097054446156415294616311635,3723878398533872664338930374490,34805427028982903952681496392341339,37783490022612004640606,2505882025615091100518956275552,25962752021863695313052503131854689,3070196483124643542324197758820,2515783121436420671368144131943,3179184781248305345582339823465,478752777568851908727478124,34388009943404070901613,206050948117026390922001538526141945710,33507511276721658901699567054591856,256314707251099346485909361,2535609513438380711118757664626,3644650234838800546445638768500,37340732067863076673397,308312391481989175639512953,196735561181581219042491285537764317066,3723878398533818590357076350860,2080011867345974151415783104578533037741968,11240882405261183058738681737300106908563052442,25962752021863695313052498836363163,3882326258719940343936451811229,30698553024673011177375,309522350157142350796527520,37488323869908681136033,2505892904176652344478271346594,307093723817705459116808099,51652612997558112589732,37340443892473248225189,35126834603619243169702,2387032527107626839289903060905,35569556421802632583082,1782829524102062568768185964459,19960278086147424687357187027769260,442483380261466868974720941,3109856503562975110220036872110,14767377036686598854700555362539464,272040041236183747312162761,309522645611327484350404554,309522645611279105838258123,309522645521233511772428236,291384329711228145885452239,264782796915679820830971856,454574999820965605759784913,305891440501511969968035794,2951402603913293970901254084563,10385831803403870950976639739402196,25475914766627096899858905237985237,10142403264408715382376749642061782,3723877189607999037300553324503,170161873845860643408418224152140978139,3783298311641415384663353432028,10385752507535755295982424511911902,1312287004208619690570959104773857100634079,9087618921352024811390322480584672,80427462265716637851542648959261775841,10304702164991035931339861804750818,85080409535713575534448336886492698595,85080409565416877166995646704291878884,84416120135610193864954839932163856357,80427868191265308566993721445680715750,57163132643667681455728475384666265575,70456386216586847059251190246918002664,696981371668389068341547059906725385377776,555392668548685893131951695983097139042289,15612209517943605191394862202922440310777485298,15612209523925131172426983630989572082039035891,3138925056327649805029766477900096087715775529583936477172,309522350373304132961736693,305890702577699229794441206,211586961295173613380835319,276871612173769171545462776,276871612173775768615229433,2416744297419774144188359546874,305886274782577213576648700,2228535090779325331316591237118,2060175243075204254112929945599]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 12623008449775718748821393774962207177679816857097054054123673300939700443162006833182535240866993376507916226798697221322209787913053007833119878855502943484854394484191342496349089025487991879424434173543828889787998021599272622148043801184184995676415987549057954746869564416981429586034214150008240067355077996694077090047407175575878839570676630397350985615176234480254659940878525152687618158443357701184278414576884329595244596444425190044123495395158205736544299019257650328950750318940621566852918653839323831698753789236089093138348259167214506870626983676095264892954216309421713203825078847551338145901595259658043369966007706669719402280101284771313899288233677586803830584264827259212384563882677545119561986625804897914041296219092490212914017581788236164912488295595674086334408400754011588128282752866163784168892292140830932202260153775610014848561248305311533567062540237707488978311170216982538009844061947205941927894520150912970589979106157644648220889514368472744621130666361015239046091926708557135429930554146739214574569428385340872558222201046794927553612366708704826268310898136309366959930822422858080451301510919340168347100143321078572297895524190941365766757696537496473959856580512684391893616745560436831789376782147966064749552602032129034900585597187032028202981833079563027462158160445827334416450081134993217585456828773930220828885567527368405434353925652961379657919029331582211985215976794806029241418510003290290090077448581941817677387109696178978702292072899533658689041219137338435956619643345605433396135613475254775389748243442125273269273106664583492081606001452032436438180286091411963722211943044914264852287478351001204748822014057595012726486837756351348330061449633724325304083664095527678593346639981721987375648704800169353023905675755234990792193197594824009796407478277970996549322234340072292624048849637590078649454805164203221146582694133340818226999922757322104416710015220732074450523812729106958318144777740742927263460463890994951286439199434859001019365190911930526222119596460355229239448704245259126785785993366249208822982868781667285101150486059591416000187949946643836327686086972987607237342161819975616226454898501850592359856006040497400549609836698064608749535343092771862294690152682584293347232402256776936834961406274511960319211847863287305658882394801780547642673694512106081600335511634321473900526610632224063295905910402299681081374094231090110501035794773187176541321315984852683064599594639289962395371822643783775711466494906957581363449958193855024407501350954433345064133583389073801248768230916017945355650408528186674853526833762972611181833807421142019846232385492580847419585936281806187054245428852902406740702144791010120584750483009038617437038853188352017603982054776660174961127189590136412265659875517150173505766670824598317852134794438050072665845848719391052340683193889872976715914844834909152411277988373687159879314385601624023686040625354563283198038185241648003891782773235128459444722171299480736978548014311430601021317768741796202026928287857207611871849054303641466043554209385671781242697522700633367849120041525147636689145721509111622011267558584056430063229560493501953458458907366859051375863306181281941702817994119537)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2228535088418015971499210840064,2535602256193645803446979041281,2505892904176598281485359749123,2535607094701207700931704887301,2505877187549944838033059223558,305886274782577214113617927,696982703249431572997200601909908598986766,76006114362384042245938581470389719082221996480528,2535609513881102575485661976594,46773717442707827685608928247306965964944897677332,14317737282552639037985865965296409314996197400,2060180080992452322434877003802,2228539926335264039821157898267,696982703574187846202461666431055875577894,691534862065506381993547226121776928299048,155537363610281951728596134646691534894,568767484973558006277493228706826122738857615914833976,2228560484568226127152182827065,27451997894371758938173,93546141257103133923010439571103382497908592613461,11329791360821988454981401644628504357270526041,92816059341002277792925200497786043092498782656605,1743228743095197694121862142047,82218566838482329883022275965746624308399300024425,1842262738935684133750389151851,38169339796712547839398329046806206411855770459511655730124909,1393962083591568830286930362319975355127923,37488107697126567352437,37488324114002409986170,3109858921414614328486222698619,718425252279174620338955610861795158900294959271581822,6228780303331251484095633304737378907406298785673896466559,10304078168249422613473980783990914,308313128414886849001101443,142243623358555412074523713743422625925,27451853801176330836123,149553565999368174913347941166700075170,4659346226404317260092984284220679686925000061541311584438,3109858921414632362678088964286,1043074329754552679666266761817007620812362219826534969318812106981216465661908483296197515657,70000034061207247849741259817339454768572628854049898117241627059260193851441669876623088185034840526,3437771711310319873228817224029454140427194120339474331820252827621852,1225142812748003264251351316212283625576941,127329320271902965200009072660459217861074375243350861004973801949592262410676175673891327]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 544561973172953961792265849555319106309728702388824390044029313522895858727155057187257265142189404607054195379766926938005113759981638637240146188297249245249686408251900125035258606009266736007686757178653368128800464153793249359676245300795445897264129537816152935181804539298600395516618954037579848009847212834621610023056263147587383252117410492582696948431421062537928453371371500515029878620090109359223571572950432711397603301026924992335747013372934557535678591044045791573925755831607621428512918121228518926471045321441590549918009669682887273679308668308346016977834013347300374723253361778965558052235956369895041541528072821917982210723573471593090306035075759705510491825436285617750720000733731476283456133971684749726087165969207491572168929056126067147265172111865904952205664616703073884537932852593454010248595337733434694763124303207628650695222368776233665318378711504155226314974089137442800003927527985015830942063324973697363833396961704102546568532767664433804752458996790115408549363552012324967985563633685129010587818197087285927490063618245719207800700868080204185311173546322598823004681865035513573939037616658667934108455021782141535672651509249762926707103648983640045818762671657781468573614727618822317981821779672948596683169276116444261068469150821791685689644865238978454604910205022138976959025737359345407443796482660218676831356541568560069286466538041972738470903989906517022046854239286387235107434645069571873248818694676826653220217515805653681971054563515473226419296556860202605552472752158888331203786270461301477750317103864847541281175242109240447877105494122087728179784077308391301603098697612542996333567843732522873638766406836838654347079489842048593368527244677158641901797749428686918858171954315083183131400261595278066522073304830034651624312490761530407007358277088087552881001818461200778302258803868098331801563313709836572358283390088682762457360668671499357807695176808120300005410458271220862442467132000887921382170610017039665883974484018683218111378464696861364147349584580113797977779773996478004191004481614107613779740593313421005081263778133325172513779007058238015205677657806047542992259276175752317460973829531475759118528780781867114043539734232616187984453720369492462513475276499637107770463903857063823206901212147874504135628048530954054426137422145284480333153212121311326540609933098131453657227836920490456403131925929097159786771099674085904899125100084360377417434653281067321553316729982356328819804471301285205276526682988806605333799756152844929839543578135235566744976538606917775247871689938590229855829495912608971570353566924360072037876727702427621163653689437538824142363228360519936114872548411986493966805541337393504424009667881352440589918443459438751825412209945467206195227580981337524240545028184040931551870342693313586928100752612246712935929688512361927403464571131466221861491472901609764473356300873360594385940731396415949614840770861555767459420810075211796986718222510913927942770936)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [461847149182795861154798092,7700017946468347115052015107140548038664517198652439304718,2535592585820304712929216272955,1393964742453208592191709578413040941537852,83086567542033780774400414646629866049,231609027349948399351383802484533902089995606366359106000449760761817850452702,1128483882054815427291976250097356114758292156196821747,10036424362557646398035987944799701197735467774,1236237474771948237645946701200454775748410263541095181,3783433712218764044866278071054,193451598099274489729489679,137753666422673856860522377429902136530600011209499,1225160094415779826884457197068861739440925,696982698705854903083654755735878830332702,28051932717232800429812627390556310316465523819707938787817506811390368560,253897639090452466386866302360607136562,1897341152050669444408255790985113852197667476774912777259704134226686921893747514,3070244840157428127491186432827,35420847241015636302652,15543129907858504225015989371882416619864679080737869724260317106114988941955788708674,2535592584787124932802786138947,1355834502567622787265263930145138363997006,304675871025422751274802000,50624433733827787681336277124379980890162179987408647894014807,8544962699511061910301552863530995256973707858536276254950444513467018057582608751980388687748057,1043086267030158930931614817276389805668424384875590832318414103315615052431671049835897297890,736400263147261081277725672309570646188336036944944101,6394100219664445276669649327258518924825934859700568590838891646028623876117230371347211496799325496926024219436385704700197675908087975983352388607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7076170399357445993078616328292995623792976281283362072062804947877198018454385248767566839448186809068505376449542470146081486590245560798512058312933994239533236410778086478309150399828330214936830867935587093266897170388243147773821037521420215906344009556767342741816050010152834410326246581241355750482536396443594625699311652654677681727560884157786703789306762369379742261994597223551180574459212276371680483060393486769807291431117488293678133836136726416196322046420242031084563069024819666226502629664001930022797642178785049771365162496573713385490589696264042730134773112896087980306773613626818150371440192311198328339723212654974364105985900892726699514596037522591959565160035427715368659201514654191492787679348395131519502475646042459902195747464623959755009203608469659156267288161165944531169584961825324183238526112425533597641932340502860895872561805845382303075887005645565043291781223080686743849429563953271650839728656625613261724185855816093813377886145507142655746956647735982147679505588143686656272080172374343823271713855235637043073670152750466538430658569641696010000540457989539802984227345314317030959052646508181198109574659772027353266435885384635307251140530846577384836113143815438896057297162445758804991572649873371346981334490294999499904695965984052849508662604537147143789082067512791464529977749378262624855777718972657886270106808229945436694970911163652463245662987767376841937621151791529437366869912814574306643657087536139164117728650619019588835451951487851156514670989337126522303442585380335682994008562907062184389691556461345834848314055756547180289845104510547419748987136799085738236239806532934078047465854527565667362152210075163613836002362614123532229896913253493485781234231030212531379452665379884603965555859094646517835806279812989413332425287774572186094284245097838254921285680219232908040221137419620819107127908440226684547747290949824083028956362937448903330439685735152003228977194122128105969962714915694564927680878102302989637400308551859294499725766895181245949824792558739557122435199290133436032638604405248415766750726388315891354016247204041082040546630712787596152761675778070655416700836144348573403461610661347044838514268888725639635381084702693148853355534485270172947264437595145476196831504427870886901670351894196590784137881852001747391222015746896745127289720347928043997464932043032833432818858809225180334426303061322868589335841606749357898686842151567793659762336187026540694009250768436725586619365505317396780032875103357911015056339157671386524427837474530699459421213023382325574594026761213017794716807234297258305117587785917203508016677607041535925362734305098293523485530904173152373536071546475300921933603245392478474262748313350353740334161898279620013519492630112226532672994361906124744349287394843710718632735482907472608668637720281270386703571051277578840939207978557391064)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4316031303732320324158857435616023886352878099536690027680,150907894869622587603185731867889738111368883313827,13871934742031161713619331778801004199894817963,11419337386787721877345766364704657783238827185,305893359197109194732150024,231611678065387977944978376454875075341958368408227267872537656269056055713109,3109858921414632362679431142745,3923664548206860621511219514746612298316375035753045794156,51026168244889613674369044391643953214639684766112025758965111,80427868161520897701195385231209962878,41524316847220711495526401364147279643898138601617842880578730030169103745,231609027349935234913117161985487530785843423819725378642160244199348039851425,573439732216810061065556311124577914871124381009645564482275814357899509060667618341666704217675500625332,139579116047406249979484643546706714410000672136629,1897354725080383816530272140122365310042075078441043213108507565759429115500043755,93547390278526606107313262184575717053297952693750,10259567954076958505627575882052614690029837816,2357317122639863572147210755577,51427927419573839626704214042178377692080650320327452166594047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 423079023058260315548094041726523954828233574396430718958563886151907354339522228070835940346911273868164963388068803115552453982356891216123604727322450081157995364090086923570636377583565222171367230487443609913812519934367812988430107868103077215425336753161848982350591307846884677625597110667065686124215317585296396346132045717253182346665978657318841197765563765145785523356215665135443754036022074587262025836776756846639077160894096589996907644674214087260618820510138430072722706514357082315479351921003925335170492806935554172077321895581465819173821604230505219175029876122027974880437380888643245454788663726641892561250296595107815626627607453727281045188129257655698006501434353336617823929460460336208522851423354181420310624514628411496475512564216844094891503477070870101770676804799531766744062371309944954522549943694274690550567123044860286245308285562299245999000280056917652652441146719158691013799289160393172800374947552387984952375496821625474004894520230093156750426748663768832632539569390113331041244918844151106276809478977905530383451055570219116304665977476313618290274279887678911420921348195412607550886534948678637481298651836974635355301917350168326634054793384347039490676666949418228432536528514937265971724000580142496874108963496020860013693296080909893771820807237708700172268693372430193790436595680348636622334488779942537401551127513524907585107089663921165609053848063272427375850311454842793335382713163974381452735191422932380727225030792050693629690541394149555456442577405899193423461751108556676638351117268317028407256646630879226625409401048029572496770145066697479561628580337915962596640012313957404985802069213740804852638632274442483612151199586448744366048251190956152413073367548018350979034568281795170915321070850907217231131940349752814948699591473564379429220045644993677603103209697926492394518988435993516867050044471945938221280286344585375818083318474033757179891520174907908211357730515450869936695625283609204224969487211060835753150307104743615699657280139486213425216480028265887325199973110643523823555385661570300997251521492456345769299740575787315114706249796793630348643093320564309883446875294251912801855632045398885593757341245105911487168627750162718657040271142908669622614181052067051853218355071317116318892485683995646466314649599957885544546101609340437412741098199238192277040986723294048915504439312229680334936013840206793294028694174456887038346259787434351253110864364621990264939859183551825743923026725053695612465325155362300753155641264205705718634380483156140465286925911047326088809570204750893195811769336921910482345383895834765292310215135276947879929230349320435154972338485805996701268909410810615037723434143024167941328584034338711614022034909278210867324475932946279077990485674730161139995944813244163284812423076249937)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1897341152050669444407853982914263143423021265031462648920866300034358583921221144,82219369643531405502515309589948464773780349787731,478962957901670937805709749820467560016838953662619246,272038565226472660842094268,1043074329268811340625692482676599846235044743059666407411536281866786880245258799765412126589,290169647480448267691401086,26395243959981199792339599456222253899642505471158231970440373281809014667,8544864913825204620226777599042087706461934501521964777721642968869899220073496977126967103725461,231609027349935234913068074236597553308250940629228926512271761952092464095128,10304702164991035156725125017771932,231609027349935234913068074236597553308250940629199215951328912825494885113758,315254231608153796673582854626543125425455302998404849276697175222339119444648863290674859409527016463300582655664062,21156353354417597737866033894978441751300411307638086986073610889679089464934489388712812962196427617124016574313348167638981,2582562669543097992454545774473059248727213204368478795455140457590946655770534171307138367546361004969861042953756876799]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 582270051040145032733601052725563080951751727570611013290687163056311171964971667997271345566470154818090261343201406161085749890528656514084634680563765711885909971830899420703196287277889561097750789209355506360896810281981248060765161550059022028496973250685611759697215324563678345592003674497280390262301450397823636242820947266858121005952137804241364686319622748413059808879924856610316579363331823339051621641913940831734981998525072496456107710445463742971870083723289524112291498120699524617770478791851646142716993179555303584359641858632358036421791119295655615041006777617305235550897213543490656656449925379750342588452710494128287222273019484183903279464064321408387828685969004561987439956773078611342680335801227162194670818804919365956153884403892261565470158714608762631438897938683718450896888694542773650426649958257481139221697547928576241090882983232809096832763140277378680951494350874332674616008724012367072618248352280795996644902090456474634832461115159379961623417522541335002917922480167790378517029013960658196336947414099232578847762243367968582407861660082895493301022840955098448489579861671837882541138868023259206258233583269182989898588185567880905612192942092387095268681648681972072258982173775621820765861803003278669752680627376833324267487708601925124986731503579907075280791616624271273815212426792602366670946451696374828515348271955286042302511684716500363864411480458155946691584448806686838343339373044048368885511705632753115972023569686308438527410214354115966916942758762204600800092189204107273888885162914474771197910981946759248603785590612002121128678306692813091685778660512982936212686409619687910716064456444388069073744402751031429712463944308011413356492804716543398671893735829132753891488612266841770679803429214607265507445283350736310285031824299293691702519394340983990025768540597444362386448406765135191273046901796141992331748485290276573257533934486886493049730379966849641184967748190988816528155172137833780204582525577588583287821553838707496476315221113663249346005557180028887143030525551612619227867814275138486144508172244430121672713561488211326376971304528605171719732306262774583207071130212271731112539884685068919937178792172505562609838826871959396052172781314667249351616005970154364077731726609373795367223644075164572945132679837413355522832722780675462247857323021233479822098743454592440029070671820361065346303946669609433048934700748879690342349348911145841930745907441777626218439583083977428898793149944512294394954042130393997274327986260899003132566513358569910333912567912578220763254277744825709544714436234612195846371288098563432997213787448411520433094087399277640588932368330708828539487519446724754415153339251756935791499896619586808726115781603068250045215263943476119474037177779446374333398746237373333619565185492170901609065311467339271241407662312670337)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [231612009349212623892040173323156464639180086061457932051092304070218798080219,28272586346427640980599130155834662269073601151022876916666455942861955422,85080895838117053599132995070683750776,430393531643407235837731194,3070233967941727076852239114619,1938418523693103515270380496212275793895814,3070244840157482172887079788935,3783299521304618261330163114376,308311653576219420471173514,37340209683300512244108,37783489987422799667599,249914336579003946905232768219685200273,309522645611292308568744338,309522350535486500937539988,217632032502421442363269525,24339485790008722218605243905122710,33650104048291151487383,31288920806856328880536,25680461966938727555482,35420883269812655268252,2003751407858846420722367051300829188858271,291385954105731089848115618,2971186667866800910915966476709,2535609513438380717723344642470,25151445730569651220407800007074216,2535607095586705494845100040617,94229995946,309522350535453511024812459,2535609512109836831037407666604,309521760167611957567562158,309522645521213707139391919,3723878398533368230394339828144,309522350535468914121023922,3763488853161210035821708485043,309522350535468915193946548,1393962083591499499602019816452068589838773,85075865770817532749033080858889462199,3451243450290788137588532629680055265374113400775023210710030787453415,170161711140884292589594017342405878254,1536052456265802220576033058906819861685247127818178174685185454235874343527555665033348162047]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 28241436079659625202220767087263792053369030133037270278081368191937844095050100089452835407638809425772174589863209790575384677807153301307774331255757981341144994935891363967952701293577174646666289316041320598617800830483326355695926174227503614865634182049206821132718891770750591114739223965182930779026226753832514205633692842568085952028138824342924370021537663852085414783353012989223096638541628763782488321704954017031455340942621626061625609538900950822391973696483668654561772122752975881106521437424038395341664546155576711399137831023285877397485830084142815535562789840262230311451890529239166177523430332438720465714223507294902209771375015075848472756795272678925511419752281877607923001960138436288839678709098011150025720254544364728441556268693751968686245717013796007623935912807481798022713279011528826617197327259842526317557301955175585320652356829129201149444955268898672034089742234276819497138971216542586085411590827048536014403911049530197513098148945833211531205715139953133049329818644289709852444057183464538526763329798466290396151897648061339643096097067252930496546975851798919980514523015184965612702650832063956915447065714561637886285470512374385762535625122281800715570295232199563439816044473563815006545482878959330541912890022361273662299407968635753818660002952243278559345656754756014599215967829291966577255710969998059576911713375423504812222160527422399701816594171623952146625059170537487940431417652783776094084207579501842937820829907236430032204149047071687544595681410608580116221977066951887831732655809482013021379758272835553016739356192734784788683111717118421494210712724092574495670651836909852798780857445876724988098759499302919824659671913956535465962037171761546512359132446298561280821940651634543061909285334541801372114671624079189622295674527785338360513016707693703848939727799096096599566004561825363448398920323715448782224790717718104187546358879659635705599818525156091536440002077321110446517868316904684217297005824252323536031959699229081660501207390254520821973502169480284495027774898800654663577145847444085649116882044953474581231290974557992072697140502729072325375331595269286459692107806596291429885672226788793903391868654927386141790127971524700556709871089920364534853660411037815312038119448640266222622098865371324055443188997979097385265446196160723215714415889088384229828274008161791827894381764297356798870227361445672228452996878071666921378040628418080877864688116567723179624103090699200377697239679693162954554386518124783292079494833174155317913961271045776557730408033023614102825038016041339015075887083627010162731131662478120924989540538069396673897708109327178050406163093437605146569602642957934284582938788398557030205493971714808183783112602557001905402408415371381706030858044606513914239266131027938741631153759579633448500393731162361643590024880526610382613179919582700158110530890017906802734573765924299697902856317751476145317891065691683689546977905748)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4090275999424091667344141689372,3070244840157428127488770417181,224881454268557395223290408,231612230205095721190081371235344057400548724952979748610596188611737497281116,2535609513881102575481635447389,25151386309448208262037769114919518,3644650234838854613822638236256,309522645737417289002295913,7601540085918316944759636296580810372331460348137475089004,421299991975367781165102763271313220431912295777201182757020934817,3109815400085126236027799544482,3109815400085126236027799642787,24015403058946036131662312263230116,8028845450187478844739818860929165543231136423,33183804847997072886505027500450474,295010370147117773816505006,25962128096456822802567500238168815,3723878398533530359980925166427,3451289535869150907563512112260591235520578544084667892192759446938487,3109849250008075445639591142277,127330109592315315005160352645974204552700561193913192118479458394639956771557117008978943]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 696872460993263571720259644960063580590219513448697452941333888068833182284337184287595967625116296049826923362764882139972394621858773584257683309710139627236373696363541333770511451168361528051655378104141671793550242511862652278327700778952360689727306364686367272148795091273213729322941566053190593920409184924935591296415204355881968658355601597857122704472679231969991212687365233693391349798282265021875439583130699362400706202152049700790725444146044861841982642439582599109610833721604073425480079448236977290923197037675718248439175833230946656961535248653796901386538658801246330336700801697474012598195819456200558124110890815465593099087762106982827705695399837293985787150132673340811356044237042633560324678708547514973121452120200330762303778259958838362800776123412578266218820226369406865218082531339522226091449037054035730983267971402393091743726508311204283343575148536115696766829442894332032755173347751651702127628656098100057632649243725474708414084910719659212560913695664613156744648737614940456721548659403177865973921075263830661590078495688901055777302735077441817141552643265737657119680334670824678835898264713040171198718592744508698495257459785502341165241650324616274815534250141361648609854497154193606951302345831889746862388910271922172153233600298250089284079788101861972400648539589152055910648060024372093589697221721029471218209171671973604236010072093042836737719002525253536688526764018989468537689061543379192205364993139168392563735647132026088532408678470814511780957576932192809596008932801512096804514228336104711344298193646428121960064937068928374943911512051437402579452318938159319159595584154835532468620397218996149402986566925933308440134780125649361222541055397184223808465571585170129212686307018178122039798310444866209727522948710041849898328689135496473482356056294452413003342885358031676998373926573489694834155338790652815908989184079963259137286428299179253025558501297071026351017083686674699545422087571595053689868291813871537008858380536184718499889784900256839249310701246818055670622895765626543689992603417997694315922935965649190983876571385172052065986425610730296455536656185852743479082145581968682862317801412119950931954557079153471392497643366720518230937894668450057008726705114309795455958441608633352048304196373308630941104197131549408807497203033769560502742940117107973920620587119474339250302678426944697371620052370861134623757554255494443793544404584047885921625860341311825862459126084209114253038799431748562032559149659124514201230236803335305917903135579475747878168509486000850194493503242012394410812529439263635474822542335300696557437353464403848166907291544231539252005000633535778042227382546831183549237340685221137593995424646824219490806422035249001568583120012313311393936458314841705541981424174429062429077662645034880552391317967718053895039408372918091798216416028884151350219650848161227440638850356351680567557000072300101)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [642496313687226693044080369734933701207047,980081014338009270775059137010055346529288,3892301097835224281330818884617,4011143349576623165840379487245,3892301105805226659450063561742,4050757422863752956517906785295,3931915179092356450127590859792,32129119577628637827801841764049937,510165873891151843736201171036836975649220372367099937623479198740,31885730681728368820354685453902869,980083673118519399100934949865848626619414,980070379864946442457597947432342210618391,119639607239563780586154025749323392024,980083674092193914413082402358827340211225,3922011669256616802887417865242,8028948908656068092696797700184838027505509404,3179184781248035059235684656159,8028959799020063963227816162058742427321312289,56377825827973983314978,9817805463238320359483404221981732,30505942512520507732433790361707559,3451289533458474023185707645136826228686245742092537480164159213446190,2416724952245188803124070229039,169496124072639625056284562359703970864,162184315222353895374032518914072781873,84415876746691316183847136778507494454,2535609509748563508813944890424,421294366515094652482854262860818900262663572510902424163167675453,302264220284781517737894974,3070215825937757376390993781824,231609027349935234913068074236597865518683720057903389201387424160986153100357,28272586346427640980599130155834700380698696296130784814622488301975544903,309522350427382523064329289,274490611761449387114373297056504292428,309522645611279106643567693,8028948916632328681618710944196503638963856465,3763492480381300654490329719890,65773149443376956446595659511041750156704953345107,65773149525028771499764264929745734795206253028466,374784271350003903954625651,3179184781838457049551477843060,17530454762476854547553182164081834596341032067,3783299521305122723869572932751,8028927127924830967967317881310944128793715864,140912772393601933086602355748039992475,36159244926871381771501860014790774467218607643753311563097251,538814737303128566913334122455995024167486479441798319,9817716331555491848132410383049905,309522645521220304209159378,1897365580588749821506013186306721526052937573804273588252964356229483183635080405,65773283362198311309103617565837369224163937428835,28272734680437969422327952153240358289110784692452108559321174264544929155,3451289531248443813756518931831953680668459064685750367193720312210820,3451289534462810300847576567350552536399472368668914351278404735509893,3451289532052403234459091154037609397887728464885609860604215482557830,3451289533257606767653333860694080967143600416777262105941310109033863,1238086334215693915647080965512,305891440447448977056441737,160191284693422927431203303131039868298,24015571433298488598595866087040395,84415795349599824209405889647301928332,3525799527848742913905338262925,10385792179652536075982462998848910,680645160898266666897266178268504032847247,980065062466017108832722621930024810456464,32209664899880449968965264942966165,8276074915343749669611879468180886,980081014338009246594919431254381796042135,84416120105873029470470410794578519448,236623354943004590835308113878462899609,33507154756036302137985025908516251,980081013688744358310837467717489658209693,696967412583903376551116361948086658016670,309522645611285702908028319,2314088926490742299400964693278601797707171,231612230205095721190081365249033350887725854119951662016212033245993642141114,628645014159886071963470845433553902192076740432647062730197214658,626962950462492773579693691499985039325782430664754841797974500806,231609027349935234913043596213215261504373512785428784314096508696482909431278,127330230831220098305283478995812549767418730087682271114311113548727590862281569177871871]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 23865738835065195773172732499272089777823304396411728864470860215591382667933290693338927194185154018255669214797499747876162321018638266839165158904905301503307814526046943782073846058391730993438138527332005284975720745408487801295530238327193462373268698853562106189320431257316601465346177456982532465619759646389344281439687900857759606776974128797951340226183229098256574019030176559745386671267322332149460548818252671555679649375339883722531403076479707967204801628488954828681645642410070546521485229374658459414955374036284666863265263732777979143699131018013158384910095212696229067506599310360711289433190841277242747465685305190134334531383435171593307912608493256240604784937490623739184016083317175995475952594839281261428060607585242665901155936232394786265727369997680097024030819946213726777683722801887226795668999180902132256792427813418643323679806248280052230345579604492368334360916861812849206394696970349726852612004851432641403994240766364904850728883212084617246981674255659919503225176768090848515212633204900497774934555533735665165763428557441558977173970149361341521818267849549189804609726670690187623740921320958049220016841508502250761951916720154789828201075913999094909299642811848142557692697895001026963051882083627876241787519954690143883070135333564315193075407273887690305409873450004553957639571102336272411128209998493599103531632767682602399599698027707095387622513149474598926422043269496565773271739360124802845291730188165547948911737253765278780858543820012837179679979690733296317731032401503991925207360987006535387865960319243042312909235027191639443140086919590648617732893819783993048068102439004238708148473442393714147216990954667950706154691493939326740020613426567487189304298023056647829619708321879471830953470206458362592339412328301571365065003570507799681472362823673119721332222841658233566535635062889834738413041365248153973114865765712058508363162786449043853422598100041185979799852757845162448674057728626355465775740044574876972644183035868651284452145602156476061184829317364227851352473964406584509996829296815988737887987888147094068071680308114303697935520848513657349869354285856209950300375279149140665611080134976852793063950573378374809049306877412363072162970307151803647679602797971663918162073679748480140534573906157853373232667348310525495950910054137999828161736320496831804607599347653496219853046791376837643440574306418834051845014793448225418841270228874026649548402591716394729568505398577143956065449078610551785717892854361622889209363143959805102334510869412531643230936195845611902900345698047983472830530001592463099746048166263378827909836021732890793903665769572545464341490242946487826293119222196514430423333576153435415415452018725605263483061574262945249912802639729304355216381353039706530251659740096028972859601197645398895465184634126272317039112581095165754380849077267610359620141126938032091396846744206773555442242446725667124590237159983737879662198902075174652044478774121594763198251371765800935689805368278564100160972520048765356910126995518815903321365124477019572263680911022103893166414444264529647354323138980402321914381420796596455449594382182691315258240180203424688094947040196826399891952842102636497310038703179369950308329268013396627300104626958390192)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4413961346328158538157394329556561232059224367452106466886,85080734004733911041550745019358291529,309522350427358332196890201,421294366515094652482765076236844423190848736275179409530447373950,696982698705854903083654755735878562522752,286547594045664829887882881,70455412472758985807693058785398695557,3367348036162021218834153350790,33797804220431612356231,309520579395774673063487113,2416730996874286876269943760528,15543241092692710128947277181846034734703979248221299935826971916595023712686024074906,1012799964618736716068756503370828487337629,4414063116168644713165580026127957550000890861818025092777,383170292175554483747653374970550822780598038802736821,309522350535479910310225590,231612341010557161540105914408521130579666627924955773785570354664408813053644,302263925118853128750180045,224881454142428017280329435,10127206492516678355345433716326323414672706189822327006951,304675872952972190299072258,276876482852898320895092566,28272788600331303723607536371880980862804123028909714216481116926247872460,2416744297419774144186211936208,305893801810869588326655953,231612009349212623892040125431574552416978246465790650866257700815257314699246,15543226261354404921831704945555085074856660686490263590269085178157373454159677499388,75529227011215181752979206167016158617198220765272982889768959]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 739790647223269691002687853625008570471910467483317501853480645561086249610887872854756281851525631988029641578765402099172209980445905767999768264643232255465491225750874564940471619902261551580499860044172146956629444582996408559963623183607354004104738202874992529724145941099773909686724018041467871841476370121240951823054903255493850625801405636172851969723065653830441947349239574911690832459191762853004665982803585568385022051594260982867462554867258820258652978560014294153322668177747045557889764131498865541273003684142357827734035557573795292415719593280562513863126786746355534593754879889520158282226913744288262052128450955942361886779113768657425389381364830293969696822938110096587778406900218498651471265355955109859671976671706896931174848529417049685351651930493917843861531028153299882378429679215768686402734925043389872520882058945798565783334544481608949356344347212446208967353957669881651671129944477506009378182273582247719811373858147631923247496159622925328834373993658753105937931430102326949772869880384752037931047642274413473670284526205245970731820256624429675691800800975302853828680158581469836758144719846342203433441467982132375283241152990178322132724447326348621602791033707551688842394645281419131578740608031626892721820821112443769623853696143520928026724341192284444251115478437238879846895197886581591074918708622617531695905895162057586338628537379913113693094802242704322817378689930780886177873372666939611843473481735817507405115678573006110140858408165323365185334760907843294918239744391088408791621271933970395624214783563905835715090293542869488316691198964795560310341283542962141252510706006697173899271371466934422035776117734229504710290430249112811456712616709858393665372341392899481963464966811373470475384500025144506335454921299875282231093763514251200276534009438602782969902717012533592620593555969045409781898783903885576873942535089130222415804587151333103749532083446426976077699241812628332258869318218944031308115250738661627045771611655310879365261217798568398102220842367814777927152532326501002302449689694350019082893040548693761201573039074068367493562615599294598888673614885044673724410660154545447427766669167475667279679838656638544308282405484450902428699228531919298178219318405161830526809524197817620812725184419523022932285648496207929272257496904780939124554783038315895245331217129229919195586188392256716323730199888514639002923715030886214916138537024673241088435917753029228271503373388648793360478730118161183546215224896861810062556019523327526272142201000829768881741976432717946440867080180300345522281387226537070090758065502167895191241209432899871802940730422746825841723109385702682238745541090732161573919887691705548344227424352050964775506965464609004063225390771928351460102679763210326511864417072703855673508560261839235386871058665487365874346800447057996352188663997442313966181454778731448488272434948432315785734910736211476)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1638841090027471652714579095282313921341471,3451243450491655393133696114980766609769776055191211115266534447949860,3723878398533872699523302991909,19797890041791246993900453969012790,3723878399419406447471489755192,696978713942564244240671073714558177650745,309518217960358054099691600,2228553225847085064084986800209,766335836433808616182557345210467535183934344572708950,3451289532052403234459091153945029328052017497763176580967285316823134,421294366515094652482140639014465920322134429526177683194193553505,304677644146900954252748898,232139881090491989481662564,232141652194122239212693605,291377689027459181368977510,276870578975884460879652967,291377689027525152066644072,3451289531248443813756518931739373610832748097563317087556790146476137,305886127208628989461932138,226095694732297583520524395,3451289534462810300847576567257972466563761401546481071641474569775212,3451289533257606767653333860601500897307889449654828826304379943299181,276870578975950431577319534,494477224470672968324884597,479970114635297418228410486,2357321966164777712659306260601,2099763938070932333387689928826,11151712112846314364934975364545932863573764220,11240882405261182860630790486927726013850757245,4050757427734017686340945750145,3763492480381300654498920671368,24339485793635942417332294083848332,497002640901445672313806707893230380549332441796041899894897485977,25962752094399687247816815367071898,14604345177679506323814398453491867,493268299551892628330653853,473925486438058561535355038,479970115536131707408885919,489641522165115132011227297,475134412329739581914753186,3922011667190995828582112471203,119640662023906837129871710303372847268,62276107652728496549742128237635731676267282181225930289621157,3892301108609420022008972748966,14604384796597057030252070629943463,119637497482666045959010526994978973864,119639120253694075939136567565498099881,14604384811106233513545798992406698,478761190094797453211084971,119640661905051292370212030625057515693,263866361696669711570978306155228571822,119639120253733975066300650779472210095,980096303299369383966520928515253647976624,119638795695526335664981796457906743473,119638795388517205922207488284266113202,119640824184120654511830176707556911285,119640337346864204264618314692827424951,119639607239563780586081959359192443064,65773149525048709919701035040914205050437513291962,538826063985430262837595218017481464702457580294252731,284086703998777223234615845033581510440120349788403140715589300245845160798400,30830530399284500837718460707809473,696982698705854903083654755731474609711308,538813640909199031662190918670459793536901695446722766,119638795794606275704866649553433798863,36160005044658189349188727727346377093506772030776078209296663,4233221793420010621737415458083164578320911550421927214260348634704155,2535609513880922431508352706851,34805288373654612761776108930771236,3109834742898240070094595467558,85080409288071160260159539982821140778,119639607219756739662440036171584514367,538813640908964915399420491977296791729749521433667914,1137464807385926933781834296249081950866702354422344020,421299790740181604436729913562109004241193443551178823356738611591,421294366515094652482140639035738111544162116112208388092985256333,443702341019759223372392846,3070215825937757376390993586576,304675871025422751275329940,421294366515094652482140639035738111544162116112208388092985256341,421294366515094652482140639035738111544162116112208388092985256342,421294366515094652482140639035738111544162116112208388092985256343,276876482852898336198142360,8028959808327174744519808304988769243594959257,85079273245348761317871070309357365658,30505942512520507894598563736070555,85075865770817532749015073057449748893,85080733578840224238141605502002309535,84415795290178702323707636452680968608,25150801994495520186889505767991713,18986563948292719939118056833952163,3783299521305122719464814520741,309522645683327904588474790,2638438573303005104332862254030849455222224280848756868848622686841064582772861355,30505942512520507678364206554196397,33945864616759575325104,36454819997761696737715,70000267721467886973882169580242222231734474610789648586681686154642046851455023464776821458963704247,1897341152050669444404639714414087557188386763000426736509789515781977819638049210,2535573241236033231804097735100,159656301906259111215966264463669798217044341904898426930162344030699817785816015203772884,2535607095143641321729660594648,36750364191114240076250,927943932345691448691006248764824157964357212383095260,1897341152050669444404639714393132911730737665920294071661336499968069014664292838,3451279658220781097515480677054884179885584137607694869271308433009137,28272586346427640980551238573877838576836944197843330019790211068547836405,28272586346427640980551238573877871281162795938254668944484842227257747964,35340392539018178247059083710973209525694808603170396534797554010616146430,7871373056362089955841946892361068296385922201968064604671]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1142981169681948993604532004294487581261492018713727669646346328052090765387041740516129007224424038757008762685737654920067717131326669182974397723383232904060240296189177816153636762277326619280871857712050983301207534283801927286230734012369478224973087918988573992954176414666241321883184665815122300575212518521419503863822802974573597640261204567354594460028872645331719090157343144493320883340171698029014848711885685835970603551986997075860062365647710536526250056409866283242544269829510129305791349694251017941669421957611124887711978805950875740575981336445836990319069879847659566223404269501247617402304756783166709902189800066435873474478291206923865735195098502806438975011805222833728013667201417683217542027963537486431809639940603193490503986121779269344073618937481116003518703105162212876534430945493446055943942615278628183491306481344841583267632073401716280606055129512916139429634872088707570757568781740702118022214954440791523080217287557121257007331450636274673208372991841929990132799986226093273083841149089037080020466612047625348769797905192955456735276829402929628415075939722546674297253587827577576747495852746963371546504995423013210171933829007691584206138094006796912267186824892247494526250537939133658657738425168100803051522624346590930620449175682683522498445704723058602021466859663561770908356174939337119085353346885891779676277008043254637273655188977614428063133963147266753127142833014875069672137742787633272620516494509315217340204512857934339542083087889216127066863094171763057031278825532675884612227866790036544643260841215924218630980607562200665611577962327581781094799464842594728906546646539521346052977615347310125512017759239660866544803839864925052204358156057388834143755536257571307161094732821367998897419472565689563388418318650214391210962139671324982666619898843758175672133148297799891641718389212314234961668303980023267164273167836581726645576862226595841156262562307203897236477987784514983513773570973686778027702997849120285193824972060420476961442436609253541501876907691463548019760585600101526919423388832626335057439695596972700380537395861858505440689387539335157000223916136413636980220348444964071686247858466268816821690686482037974457034339840687233125067431529829937001850341528293467509581005797678451422201449538925533534515880465076097327903475543595788440409298857098259746257472274940801281385006520727013475050304304359512016235191064735142247570672313657926574984927069364449858944809509225225880069461579421436484512689079847251791358850214320072915150307213712721676258300983346283840605114147112298554244672208322790702286457766082601789457810001821151510728060521567878863283068449883384895447137418867847848041317052883419255509941468969567957430482005448827109459613974222925894404269415781505787377641885291529645787416936119222720683652918879064368866430170566068461408963344227804270208140702884507424330987951094421304900134716103819171358788619998861745759936664539162797091810316077532881434083399539785914678311326097998060125029169292003018771663441495866004066832658641736810807254695330225653373054619766044630889923371772890923628102542879991160864349469286763588558560032940236540339301343676099638431660412664234913504597428539977213086098250407064572638773342749733581464094923258581119576964321279803532748251087176)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [282920816586820935652879172,305893801954967175353215815,3451279658220781097515480677054884175991331779518853839902951082994507,127328409334571696853506527563613890599308632012162472468268001789034502735123367798287210,231612341010567034567449841644774060394740699836763647350029031910584202734510,1897366487755031106367750506462573353788128626944398699595635014775377343776992234,127330170330366398443220207469311455708363004044639122089292924845250520887997329455361023]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 583122685896649713244353589053798939426394418587396239697103196474511041063560002062724933732170464827313210484947068435644623593379054781324729741608785206110926593007627276554078693700837665312092231788684180567463927175497256979120523171745316021983495394959896456218957308290900435203729604374494230605240515563181109760721708834580263670283154563968394178736225569332387199671613202191234985616099768379695357564915121286433228752329034479618268593055345681550212012727785287905944143793586805191906874352653055548553597358835824166301475898615313075779657782659111220966949671153365188383853477174662705588347073150331900365569623554911918007627697754706890925117841868628661322988103346460945100487126985688707172301052702653509426388968603003305725515258746473820830742843743482581190918990336162764947448490217855470475043827389745048172944693587798087370339711106951252584772426949989978155236553757521078109662365192429252078241242351542444529991033526520240712002205078572333264466001519939269213431200481542939996300807478729186351432733293610062221187465462545290115110641075019994337037594218096562140391374350967313693948852656495169219008312576519365951877604753111730157817365194306418260645569930882779660055653027322215347225618408013695847200289570390381400251801922319426630726415797575870070016057271908868686431896643490150103418006163469640727135953817566983087574011626704264684942501678596322922978865813115837713729178482928109927331921529159563759990790936428835304714690969412636792922081686879178957920856416522759881108858477784145059124964194618738404213696736955264869036954780860636798684310611310590485106566638396160795259140210754917749180109753319778540538380136354693275509783464904026277811862488309686473538309966277530958922697510687776469868869100020233967647863982798415466020483234032204453813788026511042413465776431946780286303159713115633580272260621907841578415216248865206144231091779335070189251336490775660004014260749695263509798372256968838508549313726464341304925196286975474295250634614226469270442915889541884490018671765763346382709011925281888441408770929730665686327967844994492397274704173243393762723959862545769545898551833490157113917927881348973341527039371964020870521118263130298644474535085937221450316809877490923350078764162495827716572056875417653794607940742732320579913255026326546964275348235975836606759130243948302872515998565815222430186169434954838311810129708573632298660464633303485211920064567884123550436129875192519657670764745260178404719288504334225770566781108108420748907544252832141619326379877336619289004385498593251656259063860590695857216296877895041263832045108511990558711592589190706176953295492603735381859917759030364981184673877099706791087894848088199234591134832211848910305899891383602205593814425970681)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421298786403903942567807699835801291014566867174307709111216549011,34536232493508411927700,119639120283450581966413423830012439701,1065629078729361650566049292977615367116500598476319896,3109815400085126236027799710877,3644650234838872595242509937823,34805427035030336991898036299476128,137389182874357719357150849273313113477868019821734,31141382964436661775654,309522645683349901532933419,257527765808051205059521837,30505942512520507390133830403009839,276876482798848541182438704,16949546449180739974310041690228444768930540857,305892768721132862574308670,3763492480381408793662777601400,159656301906259111215966264463669798079356637893548034840140141266812249806788809420746111,264782796915679820830584193,19797969284462788960418717689589122,9318698380650710997255723704930153553809920979194478505347,272039156062730355375484292,217632771273007667896266117,308311357419375963055730054,308311358410178876193516935,308311358338121282155589000,3451289531248125024751733472874944221908916251431895071341135763778953,305893211514958047434386826,272039155990672761337556363,19960248367123705070286678087314830,2327604145468778777751693438352,19148862845247819802967569627491730,20771713103854328567509899516980628,305893211316799663830085013,217625686750508046429597078,20771693296818570590425486282337687,170161711487537726734990824842781666712,15543241085456478046024114651205963931004484688671141397623706643533603557885774572953,1393964742534457083734110066568135827926449,3451292822257239667163817916808349956250644246474965006704768384413131,285340734711847585269067212,3451292822257239667163817916808344638689623999494619937910215221882333,11240523008590895470391432252665971434579078623,28272990846012063823061560386499518556965739759947445926168339559224356320,127330231038749378179641502505630328594364758606849775449531589926609614345486746598157805,231612341010530832463073206740147636857814106586496952523837616867769144225279]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 262392229214062252639156014853310823917249196595713124788857195346903079974790344040394163407788390508731270841393871615076582730743114649070884998486363274624235225106902585060155660330127738308161281366952507080085857725114938720147874649133107622701940759670261082377670384299583154233991229232005091703692520580846015137124181969036856806511183210241806222569496894432646637461157855477834133103159503348853523811684648419238185862118406223720200773257339099050131147605461514639483258288636183053572620579601624091350446400932772983672149961144305407301718048554516009786257503643726833719050809207761294177100378368467947446340960414823698423110800829897733536540412337622458291594698776432657831900208694054622498343160847837908211966262961011102582732253921254440798168041405086607469308923521512628503464283854773856110452450871008465309894519418705032551227121016957612908869033337965080107311002115264123828379996821466981701589171873324959694596141073090564321211166225589049565290165639527887382668532882982010882138617518584329249294170751401282976217413143307585663651841183574446413982915957860166697762092785518532901102893905046318749014194471829633978416748581191411029679148797565518258248074353755161884350045216161988431477572209174445405405483140870367281253646273822283743285606776190977897486575784217480779727915546887503557135817541331220401329063146013937667876245050921943811598736174571854911684641695329559495766671670328470826380586962328037196025358831152235066663110058244000448965935683448719787413081898413296548538645508987440583973161125144699239903294559717932090574600664255265338924163699612729014449532986109618526570088723518272454790487296219153477061554339374987662474324299426766525718753326466837227425078003172390731719833438383866017892318952995447451494730330560475643372528550939235666763655091229841703500356775703161736444116965974906520217539051045520399215043579674608636717934659823196382471102210531458951748986727973085749175560273292372406711688811269529831673647956497422306882778002796382216526724047483092060774367582457535139373715040367557013010511590262426094726064650334074546934100282140078806091326582990141389315610241134108907253445523293552066246717601522121879208029280300194898129602141139481401449880239955874065862741853984392077959377259354828331321079544011819329481795791684530790732643850656396800775566347084472730925312253610632263157078176354055413629201089244735463703289479715484522932066708182892092063125430478189495633525930591582865129822743320604425187266094315993284190275866410208873057367253042134558048653844781587086861992637193815727796500763310320428344324119215359931588386772612825333808802344337497032670801041119753336355138875647023283392229521267189948519797892288042647574075183476635169455437331214537915031720339161604189801787476189966857569105210571614215786935095230151581003652703398267188192134787054855153399352209591249961354097261909177385147422897730206124898738528655197325874409681003997717503050076035487137594774060356444936788770693443685843336455004063218142543470444418976294323887939596413079836)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [32322118764118923652780,51427534974987140195557451653800126163016413111690921803427766,231609027349935234912602102793030663909858861784972763385828975903120204672981,3070218249840036750417498550234,51427534974987140195557451653800126166643338198554786741006308,421294366981003229190590838830900936541232138061236568686217572334,36454928011563774914543,230932431118505036459159536,288967363713813426709606385,288959837352159360665137138,343793215743763021990994019783249576399219473296202147296760188984993596223476,421294366515094652482006643962552384929402105887396904609902211061,51427534974987140195557451653800126163016413111690922608734198,231609027349935234912602102793030663947970486880117871293726931928877953232887,4314012761110617461799204420605240345137227000054481692046225505693688,3451243450491655393132598739736775524375376557053687154197042750599162,231609027349935234912602093812102968794115481308715327677698184869077213687804,51427534974987140195557453652185409309422842037200046552690686,231609027349935234912602102793030664078667494423076344075229730684732756111359]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 53425164172229753740666214313899707015901776189514717378710095970633557519877143666287401655300477747792845786415731759175624270213604684387515757321292310427626432828992544807214222840744611416919046338600019167989113702122987981199385171958173372820742350955797180630968771766043628343075309429005512997822579969230704008901216012757603319662199186415472063230990679328332132882930451297845950356541537362382372131252914398722205109629424831118189489772095060588160069813944293363347419921530159820720398539897685084729601962156461779914110321571508863667785867920778942657986853150126958794971580181675672514839894324374291093963263958546099118883366807819218228916404742318302855307700132170325822578569404082430931310761632808000452490497038224974451415401867662533871454590374335152349802159688251247410993831319798195581378539766247624763198377630529829143108358971078698381637024679422360370347817801846061167184131175284877718701537460516771853084942309327329619291820330967224219390466726578266459215701853643425598609962518829540736469993639488757319113018453636038945373629033103803988089930733118488400948703014675821900778682203252265814622176874297084918956794655007012329032257829732951961889868027734606813041832876754908843811420452254252661654722689075143788009724567063147227064575290055104520419048811585665851075744424051430705681830564698290083728963702267257613963292212390638523661004850360469130537895403569158901485059222836164720005209226933118433638223591197742545600412199793745403674436371158894316073627060830265554870779891206673774265067245891827411716830624372690960888260780274885349953226431518434725287183455730219954502289185632902101021071758528051995126194460886204389546495858133586894675326903089930445589802354339560147778298023149905201277220511326616567823801379837452763434285059730641530186058222883692790136223277473326006045475305774659064382896518236520903386959543160824359918382205515827441814148580575279406647948037477962776384400320339241126062183661828555625447625536558007618265957877486132677687598511293215537795356713998472776904643253355764182575367185504280785103166272070377388467642629955512469549321127629702748783196281765543675727222738604985742552327768634208969417555184191326587215475658300448244642654648602235336387514058945598528892442719503707561599845488793835728296079568501766105581955933669798705004508132560726459262930949476618141124782167274678567857862116146578402346561683305687397472887249489298967479068774696283952826019508146727704164869862744395854928601875439646351553551697793045651638214171044521939924773425651675172945708621100337581902031733408529588244153611208894120589291367570395460182772730431509111855660092773472934493719385219070910844383846659644285932899459445408401319617224184553548134375150644916518190383437982148818334238746959203077759629325700362402238526097345062471035279823443261666836475459509)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277775265501359887153009235083023213258839491173208207591]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 232 s16 12288 (Replay.Compact.unpack 232 12288 112868278897985232140450883235148652160926585427679194777176744125186395071934747569339231978558197844220682296895618189836095441573731359220842411455666990890195553431713814725425931946347884514572599322994267401845737642452132720215686654888558266567270898738341949460662212013830609110129848196094020725980309847769370426944961103716603492718829291533834678283359022984868404208271723086700764556203708352147765781448795051194317873004388132575959298557735724055201492429512569169742700814568482406029809867527741684459142404006889172976169332509740333602132110373455244494252174522784893650042261759171449274599404833911851265021244968236047267287558601054950507489463470060278940620233930787036272796777399590989025323004628584711657758827288683286567990348044160652160753701450605858908911775841655973011530781930858539484902413601026427835963953212553645614938379351115044853402849202508558932864575307805844175505806278973035260257995416713053553370048764319870514179148629582889151705366469196687629549227066521069967905561649259627088539849637194171851970914524842285039060097677514415947139702554656597530976757910198306133357645758897312755477680760667248740481206793714730484548237534949412320178109156500544412852166659784942025002230454)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089291236088764157028811204292087772667059637570980391371179400450015232 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))) 12519
  rw [show get s17 12519 = 115792089291236088764157028811204292087772667059637570980391371179400450015232 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have bit8 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have bit12 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h12.mpr trivial)
  have bit13 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h13.mpr trivial)
  have choices : ∀ i : Nat, (115792089291236088764157028811204292087772667059637570980391371179400450015232 : Nat).testBit i → i=29 ∨ i=41 ∨ i=52 ∨ i=55 ∨ i=56 ∨ i=62 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=225 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089291236088764157028811204292087772667059637570980391371179400450015232 : Nat) < 2^k := lt_of_lt_of_le (show (115792089291236088764157028811204292087772667059637570980391371179400450015232 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089291236088764157028811204292087772667059637570980391371179400450015232 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=52 ∨ i.val=55 ∨ i.val=56 ∨ i.val=62 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=225 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11,bit12,bit13] at ok
