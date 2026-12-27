import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 2348851203) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719709601923))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 40134925950981) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699)))) (.fork (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 1171471) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 96217938927759) (.fork (leaf 7600842263877932630150) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (leaf 46731190509587) (.fork (leaf 46731190542357) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437539397651))) (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 102815008776339))))) (.fork (.fork (.fork (leaf 120409073901723) (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562))) (.fork (leaf 8043618172539944263818) (.fork (leaf 8043618171440365453450) (leaf 18143888236565)))) (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 86440483642843358226989070))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 122606218076311) (leaf 7010483411371519295630))) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)))) (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (leaf 123705863905425) (.fork (leaf 23641983311875) (leaf 91820295217283)))) (.fork (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528088969251) (leaf 55528894275619))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (leaf 88253503491431971867082756) (.fork (leaf 99517413499043) (leaf 125905692565667)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 8412526037914533249156))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 89464347790445215167578120) (leaf 1400875))) (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (leaf 102815948431523) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (leaf 8633913991695749628042) (.fork (leaf 103915460059301) (leaf 130303739125925))) (.fork (leaf 130304812884139) (.fork (leaf 130304007577765) (leaf 130304812916909))))) (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 8707709976289488486564))) (.fork (leaf 8707655931444491223180) (.fork (leaf 1433647) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622121) (leaf 62125695688745))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 97318524526737) (.fork (leaf 132503030849681) (leaf 63225878454323)))) (.fork (.fork (leaf 63225878437923) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (leaf 1482805) (.fork (leaf 93091568025196665124454420) (leaf 103916265447589)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (leaf 1499191) (.fork (leaf 105015642742935) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 136901614297241)) (.fork (leaf 136901614280857) (leaf 1531963))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (leaf 94905178124558541550600218) (.fork (leaf 105015911211163) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738222026781) (.fork (leaf 68723839311931) (leaf 33539064504349))) (.fork (leaf 68723570860085) (.fork (leaf 68723570860061) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 103916399665325))) (.fork (leaf 139100906021037) (.fork (leaf 139100905971885) (leaf 9298023808194401697948))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298023808194401632412) (.fork (leaf 9298023808193998979228) (leaf 105015911309487))) (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 198) (.fork (leaf 5839069255) (leaf 6912811079))) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 15503843527) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (leaf 57729259987013) (.fork (leaf 48933703852103) (leaf 57729796874311)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (leaf 128106595147973) (.fork (leaf 128107668906183) (leaf 128106595147913))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772377291))) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 51132727140427) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (leaf 114912724082885) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 122609439695047)) (.fork (leaf 113813078204559) (leaf 62127843418129))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307415701) (leaf 9003002018649834406084)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 122609976631495) (leaf 135804653068487))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 66526426882133))) (.fork (leaf 66526426865737) (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 52232909840411) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718605909) (leaf 68725718605853))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (leaf 123709890978005) (.fork (leaf 123709890928845) (leaf 1826911)))) (.fork (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 140202833862875))))) (.fork (.fork (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 122610245099679) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (leaf 53332689952801) (.fork (leaf 141302345490653) (leaf 141302345490649))) (.fork (leaf 141302345490593) (.fork (leaf 141302345441489) (leaf 141302345441441))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563)))) (.fork (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 8634112179769926238370))) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 128108474179749))) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 127008828350631)) (.fork (leaf 131407143297191) (leaf 135805189808295))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768))))) (.fork (.fork (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (leaf 131407411765419) (.fork (leaf 1941613) (leaf 62129722712165)))) (.fork (.fork (leaf 68727060930667) (.fork (leaf 68727060930661) (leaf 68727060930637))) (.fork (leaf 130307900350637) (.fork (leaf 132507057823917) (leaf 130307497500845))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 111225898279995991999184944))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279994892218925104) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 141303419314353) (.fork (leaf 114) (leaf 242))) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 136905641320677))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181)))) (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (leaf 69827109511283) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 141303956300009))) (.fork (.fork (leaf 141303956185305) (leaf 9187586568371679461560)) (.fork (leaf 69827377979507) (leaf 68727732068459))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696187))) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 139105067229371)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 114852675792889672658419804))))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857))) (.fork (leaf 141304359002361) (.fork (leaf 141304359002337) (leaf 141304358969569))))) (.fork (.fork (.fork (leaf 141304224751841) (.fork (leaf 141303956250849) (leaf 9482770506747171700928))) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3326231)))) (.fork (.fork (leaf 3391773) (.fork (leaf 3490077) (leaf 3522845))) (.fork (leaf 3359007) (.fork (leaf 3178789) (leaf 3309861))))) (.fork (.fork (.fork (leaf 3326247) (.fork (leaf 3424553) (leaf 3244331))) (.fork (leaf 3326251) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (leaf 3424565) (.fork (leaf 3326265) (leaf 3359035))) (.fork (leaf 3391803) (.fork (leaf 3522875) (leaf 3350935))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (leaf 3473729) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (leaf 3178821) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667))) (.fork (leaf 3424597) (.fork (leaf 3277145) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457387) (leaf 3285391))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3457393))) (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3252619)))) (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3219847))) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (.fork (leaf 3539327) (leaf 67))) (.fork (leaf 195) (.fork (leaf 1138695) (leaf 1105931))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (leaf 11543830572) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (leaf 12080701492) (.fork (leaf 12483354682) (leaf 1695879))))) (.fork (.fork (.fork (leaf 14228185172) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543)))) (.fork (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 1695883))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15301640203))))) (.fork (.fork (.fork (leaf 15301959780) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046790270)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (leaf 136349106503696) (.fork (leaf 86871619387416) (leaf 92369177608216))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 102264782405656) (.fork (leaf 10201194520) (leaf 13892780056)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 92369580261406))))) (.fork (.fork (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (leaf 102265185058846) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (leaf 116558836432926) (.fork (leaf 125354929586206) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 94569274638376) (leaf 95668786282536))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98967321215016) (.fork (leaf 102265856147496) (leaf 11274936360))) (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 125355600674856)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (leaf 98967589650476) (.fork (leaf 13892943916) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 125355869110316) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (leaf 139649520484396) (.fork (leaf 98967723868206) (leaf 102266258800686)))) (.fork (.fork (leaf 13892960302) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 13893009460) (leaf 116560312827956))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156))) (.fork (leaf 139650057355316) (.fork (leaf 13893058618) (leaf 116560715481146)))) (.fork (.fork (leaf 125356808634426) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (leaf 139650460008506) (.fork (leaf 14228774996) (leaf 15302516836))))) (.fork (.fork (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 125358553464916)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 139652204838996) (leaf 136354743648356))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [1, 16] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 27 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 43 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨(m.pairC 14 0 28 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,39464439815,43759407112,39464570889,43759538186,43759800331,81367350284301,151736094461966,151742536912911,310099059052560,327691245096977,362875617185810,327692318838803,362878838411284,433247582588949,332092513292313,340888606314522,464033908625436,340889143185437,464034445496350,393666775060511,464035519238176,94567933251617,367281180872738,376077810765859,393669996810276,499223113076773,23356280870,27651248167,19596021800,23354118185,27649085482,57720213549,62015180846,62015639600,178140481753138,195732667797555,230917039886388,195734815412277,230919187501110,230921334984759,459649822396472,477242008440889,512426380529722,512430675628091,512426378563644,398961164933269543421546558,58794086464,63089053761,55033827394,63089512516,63086891077,34536232497912903700551,204530908565576,169343313154121,239718501879882,459650896138315,486039175204940,521223547293773,521227842523214,25503961168,29798928466,21206896724,32174977212080062009433,208931102888026,490439906529371,543218612277340,490439904563293,208931637792862,490440980271199,490440978436192,552013629591649,34536448719079703908450,543221297156195,512434432610404,508035312357477,525628572143718,543220758188135,244120305373288,525630184984681,525629646016618,31947657323,33021399148,31410196589,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33019236469,26576785526,22281818231,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67383169154,60941766787,56645750916,302267762492004626020765829,274910391472262,266113224183943,274909317206152,274909316681865,274909315633290,257312835670155,257312834621580,257308539654285,547622564827278,547622564302991,547622563254416,556418656276625,538822176313490,538822175264915,538817880297620,279307900653718,279307900129431,547623101763736,547623101239449,547623100190874,560817239724187,543220758712476,543216463745181,279309511921822,274910928015519,274910926442656,279308974526625,279308972953762,270508584964259,270504289996964,556420267085989,560818313597094,552017925607591,552013630640296,379611858025047785011482794,33649887875507965694124,295012731564574974149791918,2525699939344351588941450088624,218841106616742743149580467,27451673835331179581622,295005647204103767823323321,311907879299243541086212288,23909610725211147210945,4026765507,6174249156,10469216453,36780085447,38390698185,40538181835,44833149133,4026896591,7248122065,11543089363,37853958357,38390829271,41612054745,45907022043,129756600832220,129756063437021,129756062912734,402469848453343,411265941475552,398071264547041,398071264022754,411266478346467,402469311058148,402469310533861,391704363136410020340699366,31289353326164871090407,394124871286943072905269481,33945864629959086248170,191337842970859,186939257491692,472847183614189,481643276636398,468448598135023,481643813507312,226526510551281,235322603573490,222127925072115,508035851194612,516831944216821,503637265715446,110874169591,86178107640,379619974628471217820340474,257527913381994995692802300,2079954478262363281442927644925,111947911425,110876397826,20203726429766389912307142815322376,295012141304800008190693641,461828554846805744978694414,494455678061052546466844944,2060145022143449308805405741329,113021456658,116241895699,116243075348,301056917940763964056211734,291385511383846930658562328,36750364204313750999322,461828554846805749273661724,295010370147117758516138270,33650536567599694778657,113023684899,2436495720376259463441191375141,297423793991242605182685478,28042366043830084112680,229723062631056051436032297,102284431658,478750269027835068952154411,308304126367774272855937325,2198811231504886504404969623854,113022505263,27747218134252147839281,470287788290532664729211187,470277161668759962972721461,67797605706495997883648211980384342329,301055294375075096216506684,102823268669,28883300220580992939598538756723009,301056475002715806500065603,102286004549,111950074182,3793203041324257920268678074696,3525797111177821447951515521353,37634727005355653271882,114095001931,308303240906033340366393677,1881880445346907620353327534414,302259054529800367040696657,34536232493505190302035,2436495720376259463441191571796,2466273982050450724810612576597,36749283289814641971544,308303240906033336071000409,37634654943360616010075,244588337076039802588686110225809772894,3109780340941191454815375233375,2357267558304590876233798455648,308312391481982579375968609,301058836456188620449812835,3773395991840173693417729036647,70456386216624323759461067773664432491,111946928492,461828554846790351815905646,30992789678531565876414272769593712,30992789678531565930457468298039665,479948568225676996370370931,30551051147248081342837,70452816175774495827795735522111000952,70457359891139638563532955323616924027,3783298311493697204734609822079,302259497341767518455140736,295005647204108173386584449,114097164674,29856974740725743986936139279012228,115168153989,2436488466673677722497690833286,2416709232076940659091446305163,195868859424670205243167116,227305210955793596409876877,303466651661380148934578574,116242878864,3109858921414614335080339771805,3763492480676610742045980365214,102283252127,3773352469772257303686535319968,3773352469772257303688145932705,2436495720376259463445486866850,85080734083956028483959120700346536357,2436488466673677724694029636006,30550834747964424622503,3783299521305122770042350047656,30911659965154702896478035426972076,3763492480381408725488492253613,31289353326164871647662,25962752021863695313034906650448303,3763492480381300654491941310897,113021063602,16795647699163657310673723554959824,3763492480381408776077034000849,36749337333016075899355,3109852885197285618142229107164,67798417171261757632956485501488140768,16795647711255721105290277674062306,33588938105376699823949706722873831,625343360846482542399865227310384395086772770907850246817080840690,2495937391638086379514631197182,25962752079892577412450064048067071]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 13453451031539909393034972268612127034431554033762959899580716127052901948671684127233475158475720551817003224417635707700593488023070257534602166374013549769510584763646183075372126278505756930826136558380195186223375920888931263499227377376936979245818277145459629590045162393036507810710632255926388888615530133329384035201056538694416996858861015844748232949930476073798822656722554912575234820030724407340469851605320913675433796479055308214714527317629722175410874129894334191977764107860928089320823409913657795749171575980423822574706629352704231832887832591267786392096062263675787032630866928783283042105216169503265705546629417397234442836049655609378513436079356232351135102422060471948097052610936421145549482232876251535456213124051134452818189231490998123024619568366401341911694432550699920735744436928422180429707323411504184489264031425039731180812631179830693887216214106941502685196787142905180148701889737492636883614460497530208281801592335075144688710820857490941899577122845553947574204093353926322032218936125735260426877182479575162853329199521812501241323285829216868874385841030427671640317067133229365598180737476876872542934292018507604047126148436266740458079041797295142167707406877355592720090888139976789231887747933916292265185507731323962737818868445488161487513577788170768075302729466496153259784352966609499092839351674768955809808086405087247849972047385375989911289730154580148184340442572625108160820352014640213563834775169657289578241960048554217868075258025318529006966487493165134065586281636339230253494299326858662986952755652923143178159489201075036406033984907734070607692991308700284017582591844738483288518917607746336818937040328611556892426039201378820662769707266438318930874045903717904114916809034437219885976167312925581976820504585232956380035994503842844910870053120973239169556033390080745479601432717153317899248245142623788926973324219767785411348468200590676527088879403304666772069217739481592101173879028555959150615584743073428437279588388897585384632040989533444298480922020348110163147374683773218425620260996276203307561224064328670979079155284338183243661859807968098109639553192554084376626281123043516917539188034098131607139509731651736974980397923365970780870439652072863875726970732053243331693501326405702697991119627045568966479634896290093057926105056861257603707514270036720025803269705452585034051750969655676373460750621335203924478281932725183418289626276115571395271380540078966430691792769125216459486793810370503723030766292588664968689964308262650391628741234134916748105924559134841767237693998614212447543189985371400169860484643056036736010856520687141351232612809895240410666296983274945925501001137018520115951834969024017171748847486588277694782804056390275704046873316386678494303540929177662731885895495755913662803242056048564398179618884413692994995969357461286958451503635986936948103644000136182156399139111327339613629377630719425080994126399531674214522302731705584634108552682015755778862544729830354259241201594776883995449281717102392503048265692449536657715204844524340286228627587992821318000927128767934379248218601426090918264080574616036413112889665944069571735710428005278850984855953943286866552847144570255587688496966296780204222081093098965114755544443518437814230350468214255256267455099693359261573132527925199893990919741913224307780469653377813280813264182466578896162195439071439205583102252677372402935032724167071757533145673553175895506152368850958460898513539202702644306110586402080492639252310322298989383465474672278796887193735521763949587096057222128715906212953881847817683868644984975814292902115727059091197829240967281210175304526052408778210973579821066960265800522893345231266492099542142259557590107698959184034447543896782094966850254224454198568498958921080926577286818159147938328742649266623247090108756820934881484465693712948768247021045545293570417075461613683900211024211583607116160839906578420691032192014174489460458716912148566511912382014598642402937188437145872691361310657660327713049317216424374395674638049443880756294289559194276774662759386185730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3109892780192054758674024436276,2476177510334501825987165655609,305885979580639835958940218,305885979562621034839183931,114094019132,110873252413,295005647186089369313841726,302259497341767517918794303,2476107384224474260752938897997,109799772750,461828554846790343225610831,2416716485041508486718147039824,2466199027616526871086307971667,67797605706496000835523644320311874141,111949288032,2466271563903663596975080739425,70456386216624325530816945786311742053,696973397761173752458366480077895551160936,379620269776376397172642409,26043881735241000870702729293337200,696981374102783361978372380764608531010162,2436495720376259463439580762739,19959772940113096557003625862894197,23909826915584906826359,295011108088938300936131192,33649779844097590301306,36601258895891119215228,23909718829193849737854,23041728536384761322409794609123972,23909772878986988360325,32321614270791040504455,3783299521305050712448312382088,696981373615698460698393135481845781009034,3793203041324257852086071235211,37191554706249824998029,37486702611429177889423,459410703171527897864082065,3464762923568616599897167545359939519116240684587058404184849575219862,3464771150087017891409395703302756990968019523668344953885288829981336,3464771153100419091149797267998219820196816471437754618380401867920025,3464748115835626727115114280918640008028865095215425018719916608361114,422944693235273424446274520944078730910650502595656873054883975835,422940876217946954250691440061029974480649247305883659064944005788,3464762924171316470162185802105032933076812249737352958191983227998878,3464762923568616599904840830451016076660415433572015171421903396967072,32174472690159777059489,30108185147923100734114,32173968282603196322467,32174472685761461818020,27451601799733551108773,34535655966782998516390,33945143970446965805735,29517817271173190390440,31583672463447323906729,29517817253581004346026,31436639013189729227435,336094070185619924984599212,355439244482743809409618605,423142632912737698656752302,423138205676134613663027887,297422908529495076428681907,297423793973223807016080053,493256788495342665231176374,493257378863210619048628919,113023029946,116242485947,475123491568991181428036285,484794307758040261008233151,489619974782594029768020673,109799248578,109798986435,109800362692,422941679686981057828743863129684988059758879514104477699739128517,422941679686981057828743863129684987980530716999840140106195178182,422941679686981057828743863129684987841881432599877549317493265095,422941679686981057828743863129685555977131302075159390421968130760,422941679686981057828743863129684987643752997432063244780341400265,422941679686981057828743863129684987643752997432063244780341269194,3464738239995748825733069726823721612083469273874355910498909298791118,3464761278867528303818160787822509210395541349342187059603771763888847,3464738239995748825733069726758379421942155825735723836228895886807760,30255578934535570723537,34682797512225863111378,4863953572553265877,4863988756925354712,51628402230519879087865944741053634820933624444263200208098011,32470161148247404024541,3464723423825255215004040003533162188103929019124659336164489271612129,24795342688717003559656,3464723427842821031947798559666873609259064029549169921985119582589678,3819512132756706032,4576066273292423926,30831778316589461103425851427263234,32174472685761461916422,2416735833167915194939288752903,2416735833905766943472515977996,308312391481982578569745168,2436525944407211570107343934258,422944692818434643542134710126945741891426943695562665358657491790,411048357058066173695497040,15603905024176264950069657268933966009513861237917810611412469726452117106517169050452,218840368692951995351569259,2228558066273847025726294823788,257527913490109977001726830,25962752021863695313034906113446825,3464730012472324638697576525273124840462076887983172313355621191553962,3763492480676610673863373525936,31583672470044662272945,691536856150918708147022711017515418882994,2416730997464582686614689026995,244588337076039802588686110220977738676,279289906678997778231399350,422939871072418851680540957051622351836601205855675762720065360828,549962108708018707482251286044621739856829,32173968282603196486590,36306615475246240863168,130087651254743321167919277344825573102409376142274,3109858921414632362678089487299,3464731657977495009007625839645158753144453010603621684104613512254404,2228552016921805903403476980678,25475914766627096899847911732515783,20122596786517113258000764537803728,232513653397617277873637359178883702669199837346231360042285342172616854508497,28383014287977294411014583088903290161253246442149118007381346236878459860,256315592694814884812985301,1904761801062291294081246879851161323017586021821884082239515391048085958237787095,297428959638095568348845018,1372184672503439754331684607323863545418717,914746799889189085788320324952080806712286,1904761800730940008677329629235149115932378786809810361096706845672151709865907169,3109856503562993133419739550690,193451598171349688572154851,28042438110221288936421,1372175367907459352772892260992396011901926,227305653569584767202825192,28383176108548599749717552237992697894900308457396606792992487518227043306,1904761801062291294081246879914020874483641628405652597211889259844146807666807787,295009779833293012843762668,232514205631665086792141694508460351634098802435159739338039866452656503297007,259947093583189105867265009,2436561009897618968197820126195,34481304692310739782954165007094773,301058541308287839143498743,3464723423825255232962972123055297246990808243542345081709782499234808,3892234614885201898028365321210,4050661917871631396599383659516,37634727000958949561342,28042366043825788654591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 83090639041175727136010120403147452290480224904185034013653220052413546164897300077280023152830578141160469439574909505535348664165666641085598857523335782599907338773446928177022518912779869640924859092465128918332727596086764902984554264367702264160636402159835997044684584158342065616194125899758068587800365414678407333813178783749659125027591614334658141460292805771735340418775329448376983727950255127655050911753455367361359087604005748360418445433929729381606449010582369474203488573476335934971900483198529403613716948215792943748803986300215068450189064674228222415622227505431606839968995501479780945550017736725228073800864200984574410750403556095703425071327629519738540713253494259913879492129984319273063385635417065860678888793708359790930741347190250336445785134700081479217919970131358564319364398284926132849182340815908163435994205436004943886405556219236340091014349979218830278937274961880232041185508511348971833566069621111486180080053227941532332420649385593408861179767533161285018662585424093665958451275226332546201586521430556646889208245984990151607850913470557446565165010996575110898423873227834501019210159273760806258447922926033951975848516347940885132821168472437317138376048693229199238768630304248369661095911707091585236943767381623901682824056207676078891477937351649463607164323779721901722598261708510658434579049587839005959739027747668893659454749294619498555409232707865059559271131746247257199497256121736241554841914283280900426675355590932780788791733185486045076631471222233869021964763520969164591957684182324450049218195892744191753946994863339345443533776014215685949319594514495691382781157417420237741463673364980046127278561201790104165056059058763717584499832633379430522020284977531082892927328993061008663253043181347979680156542276854104873684171404355591391996004745769029761075627176138794128134219752159972101502481291121656065149607867016564242257282165140104349929399480674675994779529387527672869108744075296872188141102931597526700863577718717534860114381636280243464461314486646495801738322160841801646540084101107093790067123621463587452506913974129906864853057357462842796340574448536567214906272168049963698582017001064465540873806184985919971254282451408040230903611088246203902895108541123032748263029671383411602148361811445011809039845538036694337948848826521090298740299692943558366502172972911900567778004505057167601122827295725333045469441403387600830032538990717144826395536512274891595734363395377961874053779054281025709224651696691616553795303505481945963302392821631753153323522370921379210373028748707227054239289004648732033073163035952846524514873923239105546238803304842174915521492751816743813973862867817488918741924115365779644226948084205569432248348641829953584502817933796961769405772274746090613641988143705838690357738128585876255533308160585646617339081424514596063663193872710944416038416484366222198812999842289733439704317102293428001023207251013042655521979804109828732328796419198518753673062833695526897962941297880029768620262054607542798920815831035429324844146652148515341526366642075420301376572320459297060051849384017875610667491779609323833184456475657610039403170822307609952847206385931966372269351853784579966683524326708771829481616497462894115246468278760337822857371213023333705222071345682104351154109267211448192511962770898546852267189940774646198332768179948816780671072973090620935573532838145054419597462234355256799751254286605640036324671640187261757155211648524918147960275815013199147905524658220391174686377036)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3423140386208715776,422940876217955930793346431377436357907488177519909001942447068168,261155133526676654541411342,222466703393909317098968080,304676020545159103629890578,493260478438632557954405396,30831778246471320627713809648096280,32617663014660034663449,3763492480381408725489834431514,3525804365175551058874964513821,36602447894566155883552,3773352469772257303688146195489,83086161844304760256977487909752542245,3109856504005751019983640269873,696981374102783336583550101968689448752178,3464723423825255197042915363940643874763979055357932795253173817087028,217632328424945755207799862,3763492480381156539303864472631,1904773562742534365252619207103769803966904020121979734427964535953017835818488888,203121970107112593835693113,36306507388855183971387,3367452007324409046482048128060,297423794045288006176937021,2466202654393805274084086125638,302267762492004611255800903,218841106670827709916255304,209168962189961583211582537,295005647204103770776638541,36749301299813494133839,257528356446190115056555088,33797732162838648165461,67797524626382444011397843746247808087,4728307938215592944715457995365783331179533435,281709381649664939238495364,149555675508627120747522684244203803783,6302382007719140433415855682244152704216476934334476883081,217629079942488143663764619,256314707251099346485908620,127827189972884205512141046948798673331056303552175840359171442087887241503743325787559056,1260165177169609706096111527340017896493736958324053138,13630789516704225927292148277974164,3644650234838800546445638767766,3763492480380742148762907874455,2525669721363427097910100858012,33797822254624552359072,276871759909884328860095649,422942885233814200927976008957263483827280803872417505116276298916,33945143977044304172197,37488324131594596029609,51628402230519879310873396725386013411677216345688414337537194,3464723423825255235956127476308991077149143904169194842736967428248749,31436639006588096058544,37634745028553745962161,301056326888280691521787061,459410703171527889005483193,2436495720228649453464509322427,2446459694656197445091262076092,4209143639198070324804252406973,1881896165367509749794790806718,3783298311641415384663353431231,3763488853161210071018967536833,29856964834787577992600495460947138,8600633083084024112648552952435907,84416120135606565316554517374679094468,1904773561196340972449581835145840652723586530822665329224045810865992794320573637,29856964834787577992600490628912326,85080734083947566003203784101304636615,226095842306254599969641672,2416735833167915199338140570827,276876482852902735050085580,2228558066273847025726026192077,1743228743095197694121862141402,37488323869906533651933,37488251812312495723998,461847149182795861154797024,28383337873165115884161221500956678143616181999922676695471167829435127268,2416730997464690779602815686117,193451598099274489729488358,207960035433521264924693991,1904756372534977869750089577970562555295881504343804440090712412200979995992954345,3464771153100419100129263327759287349640256083646597491146451411965418,422939871072418849853173244992966248443042030319242281683249796587,430393531643407235837728237,3783299521305050719057461843439,36601583168240442185202,2030464684493664487332731295220,2436525943521749829174854391285,276871169560024181851690486,305885389230764286928852472,232516303910898401510653594237676754953186097207874668093503599909826577995257,295005647258153567937762810,37634727007558166058491,36601582976923270944253,299838396859524362634794494,299840169602456078488180223]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1750373360447621655770644065805183108231883352983225906396406147917403767717647266595578851450154315730024013894150432406986588668595750954555257537529824162516854224720366247481139969636904834576909563425562664294613954963406382431870120192661160797920753956464481870501278273564421344386277328143719377418268922754955766523360764105007625188681428809701019438139614265892312865200566975359465792419185889231792780911511283962758211673297260410627630779692546503386078975459615956593628264273505782742561374924373427409018170778485490560048454201099475690146027839389709273753956167601410369375465320106724871348896960365478679360218095117065204813779155327133341743841008796414045328459507500273156933478346607838724592081803096002427789990259554214480022526633690444111334717346466891091936165159167671586572488293143377485820938541816105013478858397027539137732445362316906967196391860879901626679164194194140313852952956451446605544052787662949132648588906486504476624924486207016648472757883753888745366848611004135144417121503770890982597725054055728759464056158204082789387844393336869915623325756889342640276077473294605913679958570373621393690912758961710315848425190877295991399217045889961700767362033218031612537687177863950043974618063060760088329867752663409247600330812876380758189406501775826295589627770316644039299601546330951689195231976135540333937713452311526663935845078380957146694503028244878536667720222626224217549154465692433748554329281396810385017648906579273295134653299968276208203732226566203461844456989009023699513860078169597326205898179366075978395237360952052218640288168726149249248804246505349216163960774467972458273598657500239168431866904682030085239971302060859548096883565044928751906839002293275685288067823841171194885636767018963187175438661169014604222960517425743003074836385452083535732430421139416801441335600218328887588086335858708127834471566444573213341655592130940321033921781490156507456580739232811934259341712985381429927013566171512916092337127240582593684389456314470716963426093121216703920718012223795977175885645453236894821536468100494493192374171604431878939638673840608144635408897726846645851199170974301631472177260457720353203768253780281243541967325982126692796448671951185610671391753157058484924465983345412313658957414425485064481036348062309879241496416591592034039945967979883639696320741065993343897321625616962880010664197371832601381675382887812671745079464670681958796636833007129555453821366845407445168378737933578653655813381811819419261165557000590414370783585546978767211480153058496253459136763857856182204000279841194939795482417714414348401515423086992978258967631113563208369628591079830708201418045298325642553023008615746176906787065072654092360513039283847460318020054612426857112386606956100032796907198382790021681247063883294162435039233251657162931022847929369327455459870502629044994696677775476260531561858037511835601412020157636112564096991435819921429121838655429486173609753121831968325343330110396641709925152200708803302901872260886552704244470505853836457138571761580712141666335400336744248420364460077588019660669948899506819026687696758214693365839053516728234756996468562752048815668365558897969955870112889965714389984638817758573436790028688700659201458760829139783186543666629406223638895732382344756830421804)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36601583203424814274048,25680894418060366616066,51628402230519879310873396725386013411677216345670821346186756,20203696714369596246749858442810887,25962752021863695313034906113185288,696981373372557189079511717144487114216992,232516966532480749971258785599648675154150363615491774224464726951652108441124,296214573077765996479419945,83086161844296297776240185505529599532,304675872088281061843179112,302259202175839142352950892,224886916450593578097120879,28383014287976490892967564255343409097360095083418671370648823368243910257,307093872184388361979369075,36601366995458328401528,24795018356958080571003,301049538324314381729175164,299840169602456078488606333,232513653047103410783498961026692850454851051633355562349001107439898863998592,3109815400085126236027799639682,10972968550603923992478006673278454491239421578,3050387024349236269293706843788,268405146651481248755062414,493255903213783105795987087,2436534410725430145571917633176,191031531319292801675957914,3109849250008075445639591138971,3525783811222792113366019249820,2436495720228649482054496196253,284124281611710407660213919,2456268905473147156973986551456,1350402613011954167763103355187189065225894,5244132566631871858910029444336588978767122253177178498566532370667175,5459812139969076977267365565032746024156219408557503078415361252660904,5500252059969802936959366087663302721612426604192497111309364092638889,5338492379966899098191363997141184937570603737657253676422742431143594,5244132566631871858910029444336616230212873732178361672738879795271339,5298052459966173138499363474510655491560148021023442817701087015769772,1715312117806208267024827452932461626071176538723047866831634335082480195127473280221362460335,5298052459966173138499363474575994359605176223070238697647567820199600,1904751845761871141138423488730676966025100437945337877724795508605307245142611633,1904751845761871141138423488730681351065284769238652730448258992386275960439379635,295009779797226828402890422,56377825827973983311543,20852822935228749368970040739403455,299840317266700586930935489,295005647258153567938287298,218841106670827722264286916,3367337155829698736953710188230,20528254813193571655256284063373004,27009276309283224032973,25475320552990240397851951922583246,2466273990020326920764349257426,18012919148377662056769283984922324,3464761277058913741610185217204372489628030295338825061490002974643927,365111831775401148487538394,24832019504936798711636972711343553306428839477762305082907869539244966620983950776028,1385312289640021521049339251390394702085199755788077075812624039447724408200974174549948176095,422939871072418849853173244992966816350510932566014152207359710946,20852545567733761981492290695108324,3464761277058913741607627187909272355685445283001840524189984254498533,2456330566888990515666221799145,31436566948994058131180,7847227311589988588559866300362485195891549600132297791216,232516303910895109697800144628198091495473107009843437167537517456999872108274,51109498005690062056386428384689566016510844780947697482396676984862874867332730327159096156675709648782863046394,696981371100481599439300342064004983592699,20284291498607521620078488072296191,37193103907133142898433,3763492480381408787072150279938,5351972353300474418088697504684667501461690653626514036999715865892612,304685907621590061551490824,304675872881044339707123468,224886768786349069925390094,26566338219360332322576,304674101705382887438456594,212690597546616853208713673822635562771,20852842742269377844962655368681236,28383418766169153598478853448630427514230680828011351976126259935459579674,1604554069186609381551642023707,985572726456086715787134918044562719807260,1904751845761925085719349351652812727649530614839033161938954024400317294572377885,3644649027684030510063299106590,745385576194875056501696617860861653152293105684911907,85080734143402544896157597950016788292,232516303910895109697775624699544237273741369084264658236070253691192661153606,3525793483219698919139366246216,36749301304219057395535,15416453767772203485967539201742675,209168962190062738281338708,127827189972876968396135736935228455869917803555795029846972184474037049379075860881905509,1904773560975431115151473729930843760352568645812185730208442081716225687344289665,28383216559987131739380598384661671734554313382234506719144605372625360784,28383216559987131739380598384661671734554313491231259058411510321803859900,2831217935271476087941829090266533215623206294230946806551155669119739581382432711,299840169602456078488573896,307103759549054094099126218,634612517704753369100808519355382389351583073942017999,252571818856393613757007678943158769618,8578337506397317688009000219881931165777499808524802020556896052453590498720952814856025922246617,173989768263810090963755727159477591571428705474640108292976910943878622226230863905481648054893678283930554201279621753121413109,469168769673423519107585145585661494247840498251568694292810168935846340745822487820383372174892836947640407804516350,1241473706849412540996960713174795400583167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 15720147461457445768390921387792870186935016783448924153313091671446777169862045528374701149759012031543709619106678938593168133230499392513546395766803575996340280491981192733414970732372237868475494274880495942782686047352073255225630329916862668830299046041067267341018835514863366074761385486264607264405308127593477790692439078171688673918454812440629054281356631684204734990000337256118767108152506665038772852098972643682979190474172943632794761314109473439497979280649188322394569435059470273273192523295671116735172286029463710495520704689817506719246047551462723102192020504049494710059819100376411865215220917193215613567410806750931388477366028667469238758819714030648993153853446329515451374291426523327263680773886454102808297677657168876224778849233092688203354549035871482664137220651017786283448817126293661736724965655072303644614435389727129654537096699123673313036621477509820639636312063922220014743826937159767941832171239910441840031798631729598119920565978455584997042881506273180179438176623470000934649391445819992572343318209248206096210944578934917548179208376221940351050357896154033791134201905544781098555264665515808014358499233922164453216991820399911041048543578767580710897580463339992832042602474746063269973723091578729390084512246943854671048739670857013370047501821257301399995126941914047380313774627259312358871399887202478564617834032822539568406482951598057782210762216547770393465504118360040698304144062830359646052171106485864561585678620299712430501200066662900265724582610926188342030096016352835522186788155642409578134041974243679108243919297870201125129819702230826864522962487908505386374596001644798985655927467102596257134504948147781199981513179573679621076189368044168840369402292502088988894695153616062356752973502257777103467953201099776680515245323504547911888748369933053521720619987142372886272080448262471709416373939529526794400098693832858616992551582147770165904325321493367525186413395587702833259992626306237455994357428726631468870220847096728058936686878103944911692141605608175314103598416944533685868579022119914375029087540288764983660475032442296565258705303001883571116340285919881872045664997836741321199205225894685653043697800146294187732387932687679050336092298742785562764810122466186512746224163069104499883153043813739999056191457674037383469769728243196244947790067771900442216569049977162003052587140645872976045084572609587493327384406221230797620792413487163730650458242685786106559619618553109196012596949848077384773715661903336896390757156352830434973753870968239858990115793163297607430076731997099882881259404037122107452055008083318305142285854073221235314789895608481438328491537660272402187163300856308687433021068733717768101470509915434886945517250400408618266707364177589310688508115733972236610377331937066439333007712287067581792462591687555395752279736751164404999204842349129032267665828453701040871451650964592799731885664950500472214367171319341933587218507721782094842121894628403595439478939138965537945694245504510946512114305636912587910087941314592888312625887831612433402443470348120120851043574522267763674253728058933572587003469229669729161499402101130318640739336152727362267725930171636056742630628295648825092607571919498413480701463746810579580415022978701618835118068)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [307091953344616543834380332,275659882034579010687375406,1372184007727142952826290447714084516927693,28383337861639954971134411087555309292130182467772055697975545312140237012,3464748115232804167404858201252645475409462082792298183489329294121226,85080896432389933723501952687467010334,232516304045719527008376368054659399898303713393608162019791446155206434134307,297422908529473087269968180,20121943073168304481256468979161424,232516856266275837632499368704780094338310827594230770889369870283515936807339,422939871072418849853173277662068207272834457286058979197711194556,232516856266275837632499365709797730200817728268075686414363577640450844957171,15603927252638122231695721888811703541646389692842475377029219599330927154502640245247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11732844719689966643400026602935241790836696107540562527552708192105910342445813472199586093862250056248151528227458546770995874604797546095673352548975080525891590570489693890731639469198030955464098694032313880775499685630138835741505158890389473610346765051604702768564463824717073251815576018640660592834702856173248409781738871235526522596307529582341496287252930533634819967473124938541453186482554335673489929098902138704063049899954994425089313504742850680290111270907575426335901493792854091886393501416832763833188165410748710853986832169861197577128357666997309459602068227096780542150515636377632724415241980976418219322096439937308803378424653337036644055858072570452046123011963081968095954486137632877011465144381385373358737079241352834881877533833917249435193213730805203818763608328908581698977376710597721866107378624255385367098900637166489198398425449198647581368962347796515159201338876876564047749256156137129238236868831290450357224345889433126464006043430879876914547782701716293973199187319120992984832347863798381445170356724865199431870345829956979524889646286354706605742769026606200579258980894718034762410736589238202219690226898348167124302269589112041844229637991729198430546071506637948830964694748693729975459002154004299381185092397939883569954533534926058856908065701063238932699300575700843175727081207632899672748237408037132109676247263915646295522257836210261052156344526724375323451448105645479278828973408328159402767362519117884210517319440999041311279871944345886628873707973407148493848497792511008512477887023259393646422896093500938333199320401017478342904813845433138438491635034317481932811519833544976189384144605015911911253510819250191194672387991817267103374674826250009164403890169857404460092944070671117578949406634454186102533940984939234404607498811660147972631405957655608735872590567977589709976908734852640878040431570866698210710275977026257097932692718287159653803708543789344943762139935681071524462417580393202143435632370036920883819036979593091817157081665430296121535718516969444155600211792902738277824152438326206739144405172297288959412087756718598526383687111886851023300140691736835921653431757705905887704942355210904619170453097169210866890935826931678652835870633827998829893813246515201021253776688335564658827120514941556663123913056711351425370422891283046313571968671266840196157346281968137803042257169569835412677058462688606055981833545401388106607009249065008876149128858429449662440387909550033811355509832906187716761818031968739454863899306006400187875902666584504503805040094715298219795460584031012705578483165611316114689131353657009786184580396416235261308828941505927072091818320762274605398068315737907315452408579230946891829422968276257003094214023551616391764538148917969236657241581397640995856267617661945399716)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [31436548934595548846609,85080734143368687593267697174912047635,6228816243121226863909629223116287410403103902066188360221,422939871072418851314674898657422860169636438737719416191020079646,2456276161389500435099696273951,6081576923058056742440681112630821317129892531762348595752,304685907909820437703203370,27451998048306876815916,37191878787283049945645,210377887775312065143249455,252573928226992393678359785033706674736,422944090093969616967062898410401714620365064400356291127827929650,301050128710209930880227891,3783299521305122723869572930109,257528356446190115055901247,2456330566888990515668637719106,51628672048512486921801397305064146956719246783662310187506243,37339525052583531092548,276877220704646869425494597,2505890480126024288737435621959,28383337879747938195532244217309337340755994498109823036836306330160372296,28383418766171966549225925245724177176210156943997064982170836779714648649,2198842669479695075289219242570,10385831759876785952599403114961483,10304702155317857658300829524957772,169105504106447939581218170335138669293075978153846962061571498240022422864714876124863053,167498143912745515773386259785508854350,2466237717670549623838492695122,295005499630151183516179027,2466273990020326973540907391634,3525783811222792113367361428163,696981374102753636903678039636833735809784,224884996043419553899518937,51628402230519879043264456338807759612845620340266950204496880,3109852884902137712962876283890,51628402230519879043264456338808027007894105982406328415329270,696982702600533162113296851814684260572152,51628402230519879355502117689359835627917737012465866004929531,422945295861559947298077328393039059913752623592540484404509580284,1143500079958543982868608774766493336706268945101331455]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 39534915296504528042183589893785672875451727661305048709298221928003093057961978915814430618700190584633904918809850020338938382778312983537998641709720322882663846233350269114032061107311454240777631384544646463285165250690322317924562352825183452625724149510086749510481858243151429317628535959486096239399373534277377502612736586857424960284357609239241544615184150883148981421564339135540913769751148184775541878752977701275064051932123435182714749382759389694960403850207254303008904251904735550523709355392628539060771321871228714869500818449300536652443491967447416956588631835738487011769461280176866435102115420023638604077311540959664394491416554904271628172248984569395183747851935142639429175315430188734851734397414631587117542652147351626798206975304828944171841119579052495626947079792369508050452954268835157105003244709263065549266653143061127268022529770319426728255456620650651474398547982540926658348814505704676084878799340685940148043842092718658629946058712286021923979927112722811762757770943221750165569843542546863556407603380416511220445318036550307739068678461075701091839239145565073399505613511076255318897389182060143052800361413261425227788492871674955573251407693493572377848628836346924530394357792067226020948315696051470847797652535740674625401055966391207839571149438698580821072067089922151772406008014656090655032024790084250828657170851339795879809995396085747071978670622428375399499811758205407102307559549584555033636110204684332206887414650629992947710117925640004806477451227966678088777694971352406516428840684488833914050941771897910654268593981415842616147669337427845783820780515572952407317441135063541912030568922546138581031025842969734581446763843505759443636875323682176594107579564675162609514835969867043875900564500188551791390555122418050460045219713584488716091496571671292583594513169485363986430472611463791617492935969135661863656009656650923460108766706554461416982171239989272057666404170111669440018153625566502437945226512760233450817502398133483465961728170752017356805907353872150019498921779775515577331683635730038385387889993291822116498451245720400919771137255749340156727317668960305194853132154117346474479414137529098747858618352124080832557876264710333952078516730776812753221539718202462644280614842786606338180473693349780008648443929892127451529648578338951557978644605877568682578977948642569198981848208437327985578819519612286352172535391254379261582352740020552216737319461132358354118530631730765028885697766491477412918306462792002872093995150389320158782905521211076233852211623072297851821612719174087219865276664784758665837596508204212808487463941169692434021408388878586898557487253050176188761036347098691535189728485022106637656426873592138528233878038353604618495775535337537127278729499689571398812660246499814810923040898191700230473428272541305818293934985533732971350556148115831839618190932560102920728016525801557893855502784029186032762061385663512435923942423061182969886882472413005089023957402941)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [276871759909884330202274870,210377887775312067291454528,1663987281216199845492444404803,307098446130153936842038342,299847253152257350917987420,224884997610687617656724580,3783299521305122776650426031213,769323143817780596318960215081777433405407671673068660,299841055046171616815651957,307093723817687866930764920,301049243176385011509763194,297423793991242609478179963,2822658050523853139839573466240,23319422840687685442696,31731822944967077960902,379619974628471217819819211,51629137927156910152057899038554432766971394128693532361137394,2258274672583627942038856703219,18499786108131754740537671220305145,279289906697023172663287035,3109856503562993133414639049982,70272939645390252784848570337075176300252880934424158430045024854962568534398125045592117389346151770,232516966532457706278738767451180462196577072729457398251629061594076507184483,3109858921414632362672988462438,769333375801140106373185518488303086238622350366907754,276871021986040802896420206,769323143817780596318960215081777433405407671673068912,769323143817780596318716400257131217036045186066783672,769333375801140106373185518488303086238622350366907833,51628500409011909942292817313649764075901633524806625985994171,51628402230522071920223000642585354638505641201269486769839548,51628402230519879400076383502981796460327245678399508685168061,3464741531004225887138044822235501301943546704264915515226753155898814,51628402230519879400076383503549931710196720960240613160033727,51629088887299602711234266977242499041084584299680957981433280,51628402230521340990954810813775408615900860409786199022935489,51628402230519879132483776668636652735388153025327590382935490,422944692793914705753672247631724600198716810466449506681211493827,640152901200179670277103203654368771822158478171042297188297350596,666480974117318966951582710575286379901882252021179575001875094981,3464743177313061492885443388426839680704601777073437981558765733715398,232513653047103410783498961026694500862461519682452725884797240281527827209671,51628500409011909942260150206263094706579936199101598227406280,422943889226714086054958580638029739853021884006758444083285237193,422945496164758343583554068413942472723337178330728778855550459338,3464771150086257668848630399508131297442275214068318806911772573736395,769333375801140106373185518488303086238622350366907852,28383014287976490574157588015953717096539435013837348919555799248034471373,6302379022968046064255561588819804013440643096800031317454,422944692695736215184542525431073571924437956373125847990087359951,653316937658749318614342957114827575862022784866517826782191820240,3464754695040684468761927058168536825729524099231748443985197835132369,28383324381670839804355091900168931886414318664841549859148598113834278354,28383391821032027463723925388668032281425181296422082821363544228486880723,21614096177856997785120152137194662562944323246526291321761437296897340228553681739220,769323143817780596318716400274056621322608347418893799,2466273990020272877568820813288,3464771150086257683815138496430951347283423938576578911582996845731315,1307904924300099294387125122893900738879610982072560402374727250043663105798308621533456440831]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 818741199229694673871645941181669127016251524975730884896120197015568287984573761010962785192588007302411912673487944148911932397104046638572812934407237191764875617471808003621603548413242920273720983776354756598466267835686594552127059605926810504650980873120607673789069577669249045278806722645697537526699305478231966717719090535191840912570164933982142614292565676184321626495713977182471234187113416324755499936056758287392423026821754051160812640376224208947627587908118525228791344781930904329683030173654372308687110362188189782762970836083491926030813490499780815596683120613736897399533175727083733571470345698786198818695520024114835588131932208815396872567415187046524792963542298635965239600104960985681190751335233501256902352956864114295142331393298591105157884572633245079516914052248129367696930234465763742940436658965107623738710967658116189425879167429073241510649469832142724548823182300574692099388014509636168223893801939750626859019969394045114005788444940962240086564453727446535559924853558118565316315919413162937021836288547441083124581318640696818236925294164772276768530216599268388357521748581629766066127158442653668846597720713284801532987316864631531590833037356253135978845525489321426612015775346764088585274496658308671600024856120700425407705140554140400033443944054393435247998912820034977682866402326860492841729995703561097175886347757306489957194276305306273271375587145305804107581064793067543793236828990532038990013414769053956006881591727872614730919498575922012479496009947924174572888539214094462852824709458423592362213032914798317221328161753434812807898800934999545851227877961937320483341987879026555095865747073499225144217688846797154819087097193435292972834372720111580706726222723545771038848844347865587056657745204010694914180043291917368383388906697707573739289343624152435584565330334963714514753034194204348804926862440539282269815642555495084499966442018456624132298555626601034739181937932156980673328083980336844066471846198463402907113482589644255798374925854494438131538721901621455874677326916335078029270469673937333961526492723852182814281638681798757636526282510469079223576651443103533483783657421073422814499913738405882734656642672330661058251319748685299837722537276252127743875905796501396753885400647036396125443442553927606582766427093926169695180211326981239349675133901374542498517337734172052912895133391057504412727175195584704083815648730258300643119897734442264859509741582088294957034491493913056387289799477163566387348049268509787991321265925988367136089038939307765103223183939311521280652109006256780687268590053319409627894038736945032349801334602535382898078339186535270061869914075276928532513115567383596354653299531258001438956253535014089236364039384347963120283352926324436437031704412188304779033276384287214515761090416574360822858390784385142555241148945991912636660768297697951025285010497540473197624235102047466651783405914405364012376243750697465999188828387658855112828445948643453380957429477532016638681961938563899365773361837839570159440186127852006547122854850228151981956090150197248318563446556992213862890233113349837602030005)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28383014287976490574157588015953853218791448555296503740264685600427122283,671417487789282585078047618122961758009326999982085170593956535918,651671433101428112572187987932273551949534169594482212233773227631,640152901200179670277103203654372098414655018535047153190332964464,646734919429464494445723080384601500434585961997581472643727400561,28383014287976490574157588015953918562312197207050027650317772883349118578,422944692695736213722951614332667950975148915062421127063814446714,4576211425201856125,31879811257309774585476,301058836402119036642303621,301058836456188620181380743,3783299521305122719464814517933,51628524928948602813805107429324948031325353005833290079182512,422945697032013875591293943329657753453423859866616106013755711159,51628623008664679910735334854697874468231567069343657810108090,51628402230519879400076383502981925206091331357948098194087613,127827493359227002672616916718265448488312195860941926437261239320129034900307906277416677,3644650234838872560057064103657,272037975092747905303879408,422944692892006405049094946546024527963452663303451032818023309048,3464723423825255235956127610146131369724161638698387481777749667782394,3464754695040684468761927058168536825080387956711752159996893864042236,304675872178458608581353214,422945697032106673638826851809878515824581006540851929606152691455,297423793991242603572076288,422939871587364292905294475599319277890490531268100666958591991555,2228539930172240834951352033028,6302295194155258704940600186204347340292628948446144798470,28383014287976490574157593497521815090733494261104509356554521467000102684,422944692695736215184542525431072922857620078576823155080467226400,422943688359458553315620311704765209630993502199952040834945163043,3464754695040684468761927058168536825080457281353952141292288214998821,2545509406827252449943020936998,28383337868228602530956675874596707587634631034184558460051086249856769832,85080733776914257448889236381496024878,301056770294751575146143538,51629113407228256297836160651730160348234192393927422590754611,208709403930371534372746666376315182904,3763492480381408793662777597754,422939871587364292905874327645576225878532943865908346355352248125,18499786111760451003080585175998274,28383014287976490574157592400771035539957735956537821623083298118632906579,85080896432389933723465926091082080137,28383014301142335377549292030981877910463946439839731133278032779855962028,28383337868228602751698893310215546352254810393331707792500161127444815792,51628402230519878820202557178437046674835027638347259311988657,3464723423825255235956127476308991077149470755398414951953786863525810,422942684243974003119476712720941425076743428677225755779617693621,310731423965091309408526262,51628745608298448484455709470629017248046085949268670458798007,20203696699860567391509100359098296,3464772795590815005022642286923611742408517802857909196883217248853945,212690597546616853208713673822635564986,297422760919493896913395648,6302295194155392531189862852695033301404726494900226269171,6302295194155258645042925724937452507840611366296408203252,97343137986387418821155812316313490375847689117804443388981763146284525345527810682378987309185441785,11882707273728932961566871620643741555864541543203369240676083750210394878586617019641349968666623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6726602186168332312215875070129054908555587712639172299247258317458399286686644806238903419119151938742195580534914329415988097602347049266487826602775688101920054963284139510504245098814654677103809899584325077331365923438913183290152263159622027396048376142013090516857435194073056057812165082393708581517636385230077238301365198669810317535531957036765551289884748505916240301416842533633005836299912335608134215561794156214065260829258211798470548196225241619357861638325425289712656865096649091006833537723672116451489237833550385050304657242416371228694408228076090752120106133951348400250070648618198787589113645419795588764198478287447455063357409246837508268563648726247622243920695887711446968975217778565711074998805974817807241579501054037664032208105240659203992702450494490963433590527924422651325284182532950357481158325243382267458854766442208809761303273559223657659642046284805595512416193314705291438031503416361274921763111705610817846214453331732247280303282251402140821182256199131263794988288331199794046914808750123412467671813753862471119216550467235457594717457068415563125277219992949142328109919287467702214295520251376836557525479166953402838734010827300905061561556580880368803897294338521623869232513708090976805307550278188514961152091444249833012365521555879697987209023348886874494336247659686272055111819999787079527910045907487294876919962880347852820728628844931532514615816381379234623922034905899973783335147575405254656524830604723481452700518698580517997074878107088519720307492869190961609070675373385832371323874542789509395837688186039309071255439615711661378763420592542082822287176074486461949838654795146563317067458121921134619146739300294825110882759233704445977379823748887123668261591835998514884968742978011680797278633030647261241149432041881870195067194802107602823133744649368464765565811299179469586881276837307049644398161765462302453902736889777309579614110035759595858984875915635269547878980107453183632825908639854723674420197528997081994710328401785147623907709671721604855149276112114561632992885305021192367925357053992089530735474742633235394057897093592176492630726616995548352724403614973035231483466270953238486165599063630788575429780121147880650404699748118548339615766502858829486455153536756553502378696428986938228160296032366970773015487309446205728189507667912252361983911727054557743582239793092522516962665074198720656244911562973786197403903764647550173108793122520108188794236635631915002813984627907058087797451650645172481876938933696558360009470333845727025763291726241502762031711284382037113941607591616637303126754218566079832219924792706109898355364909107277320130649486318995236914512314425913199132188391367270009830412197902939755809612820369746131531930605008143298333057573425277170870005868936806178711695693025976638171197273520448245685884082127558772160451198081800586015415688017380153404888067343275904224042112610994418355361536153266187845811762362703100257204296536355382894155956522508872652015840433921825836585165104120445813570353270038941197189466852709621675737171989881405457011299489038920718292228351386969274328663120033840756289088522164)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28383378301559955746133957837623131271879727994114617959476020145506131980,36750094003724708782093,373638795944066013286939913910226634820253450942524801189542640052131993657511,6302367041941526736661070798824201601526676643284729635146,51629064367370948589321907806165628609567602323885260993896780,422939871072418852045425717322874887347307602685444513928303255885,1904769037736517391955809800115015964358942640165163091012274852923731529639567697,28383297421721561379399362684662525770028622131559938965969961525393138002,6302382007718293005098312248731520078382251558698295927147,51628990807584987026656706605508325394726788624407396180992438,6302295194155437132680259914070120165809086757776200212919,36601366804141157556664,2545513030061909470210749538745,2545476753874813100189535609279,28383337896202983768744304638903712327153078009091722371091643415449739713,3464771154907979164710011752625537178782299614138879420703756325396950,51628402230519878820191666147879551933052509128168192890282495]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 32816594056169889495656653028901900225675937564121605964704874750175673311454882641760802502120470058282334736985341744955813191524722097772329350904094249256735714765643290774873838897582525758572725165071984055779395958353667146005669090068867558719804548711396902929579688962956194941215921692710080484346921919110247466132214156690179126188665378508612591046222551513168246501598754724005978676118470056797915496141569425645536720464811963443654044780026071053376128980424169413633807536185569450436875459765643995656590823725653802049640995896169347734944893669981888271612098594403738568964996621043703725080336034792967661393659782349741988573949565564412995224218232664222561743831067854203808015564397001471255683459277797063937786226242279737528037745203897577197243591330479891416946018157210334028678808196536158138806742948831794747484844975946621836227323613391499449037149299060870076096146838517839532527571116401938598640835988615547450837174637209891771246239169602870771786095709743983671632589183347899950577715328031064805860557515278472002271224102048061682257756246706017856883126297577859029845937922511151165703910301257614499520574979421037507343009441071181210960178819382076750207067358626944078043110018701952701153073143787957556528341667798910347545152110356872901297859073340826464488976988434651641930821302390149971939379359372522458642192686718067093239149590522862584319450049459818354614192731012933638977982390012382230955163112417138774353268415020025246040779975791927638354661817437784154895938484978979456165439127901635003732939022455281289572913712228568691696315603650268942876830543132945001480242335339943025369177473556402441749322409613641300453948835199833240558135908481733697808989325816082605619099819038318659330657924485157109050601073826572335722564265259279094203814535648640606822384213573378696193146504618410164765340674705111390080916615786790608919040467468800268732222737100354061335135763168494862142331600179035728536348107093263823752671777530707553259069938821723791055496090443301635381965755614854057491137877366067451613953606057377062110090507266798535125444954938775823696760786585770602607661875964854375386618018417102126270018278119074334289738973369404124391818403191690463473649195157937885994415733574165851029957682958476230797220113892453435030623306754064292910295867230692860615902955299337966673967007268984171155991763673362823926431537214845733751880315552924574401419062013365269048608949301224459747688341635664796514508203778210852617146595063659764537569147375624234965093822915261155600320190345162792535455139431645824524232252013290675136970780426353279382337070329776531603054159358563668462025237852454506465860525308033445701600369221815313289344152281052698241529934925297821419294489710760848698355674587805318638033444301428103774616256719009472419043455928030805940721982406609)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93911516579318920449062060578263088017095359636300]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 333 s9 8704 (Replay.Compact.unpack 333 8704 50410090369826871495985817141964693654164304220385833269139174243061823440427725762261880300447587649203769722404287984009959274824742632346918739394117397999617366100040835925791696779467456208245373971964562562391692710728406506086666393382887839066118538403953188398992849622126054140033872696653655267859066055549912142173002840231445857950137558403679747646608600370552333509656168487312769240664501693467143556455625923330020616134579087604911123172253301612084119652854620501925983482906420388574459708590835847678898926579012588226115383493663157730141821993954841091869350010897283648919414834271987055749609173072713468562939397460119649244285267619641262044707333770648528243906787857950994789141205217417655482129242884742506456275031380889869797604734742398293070579946057929423079797494260269712329192251639254231343230492747399946193722133184745640303925971694777768105302380816366642667843016907689239992659400654345864303405290968100385467033514060002286689500406462360574215569998039724756297697524093427500245068212624850072195415837785253638008531855933329876863380954063401043033174727220620710801276668568293240945737164936545213507333892726805820869446334610940955556469881364372689336107755967221881049089858634298807122567588822707796622904990623912055649453183033275326157788645005173696250280506690466043913026522800502136144349861368578864941530121123997564139813426878258132954406598308313357991674840167881693712430710276854611766962585343954896018200339541287519538979428349679199381914455293116474311676932533774897124876810041492448092402746779702445900518123063046082654034187565907625935261642442731535685856527542077197272484276479101812282524547190958598318848949155573210365947445124638362079289422421066856638408050418310545521101206168658039460730367468076864915146920810516209528405833612209908192158755950822059259166068133256087065114723402283970)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611680659216764326225755105050360677745424061513596928 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 9036
  rw [show get s10 9036 = 231584178528552284187732611680659216764326225755105050360677745424061513596928 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187732611680659216764326225755105050360677745424061513596928 : Nat).testBit i → i=29 ∨ i=44 ∨ i=57 ∨ i=62 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611680659216764326225755105050360677745424061513596928 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611680659216764326225755105050360677745424061513596928 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611680659216764326225755105050360677745424061513596928 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=57 ∨ i.val=62 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
