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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 20341569134595)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (leaf 110510650499205))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 112711552868493))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 44532435656713)))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 79724190736521) (leaf 114908697059469))) (.fork (.fork (leaf 97316511015049) (leaf 114908697059465)) (.fork (leaf 114910844559503) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 6641530511650192507012))))) (.fork (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060))) (.fork (.fork (leaf 1237015) (leaf 84023517546408279781031942)) (.fork (leaf 100615582834835) (leaf 118207768879251)))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 13745439023113)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 48929945329673)) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 101715631349911)) (.fork (leaf 101715094462601) (leaf 119309428007063))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437539397651))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 6862900449933387776138)) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818))) (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 15944730714125) (leaf 51129505521685))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (.fork (leaf 1302559) (leaf 88521357615255)) (.fork (leaf 87421577519247) (leaf 122606218076311)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))))) (.fork (.fork (.fork (.fork (leaf 18144022470681) (leaf 35736342749213)) (.fork (leaf 35736342749209) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98417499201667) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29139809902627))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156))) (.fork (.fork (leaf 1368103) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (.fork (leaf 129205167055019) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695749628042) (leaf 103915728511147))) (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 130303739125925) (leaf 103915460059277))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 103915728511141)) (.fork (leaf 130304007577765) (leaf 130304812916909))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044)))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91277957880799342247591950) (leaf 97318524477583)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 131403519221903)) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 105015105904783) (leaf 131403384971407)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622121) (leaf 62125695688745)) (.fork (leaf 35737416622097) (leaf 62126769446959))))) (.fork (.fork (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030849681)) (.fork (leaf 8855301943827497287824) (leaf 1466419)))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 133602945179827))) (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 134702591025317) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 101717107957911) (leaf 101717107859607)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 136901614297241) (leaf 136901614280857))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94905178115550791936065562) (leaf 103916399583387))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026805)) (.fork (leaf 35738222026781) (leaf 68723839311931))))) (.fork (.fork (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 68723570860061) (leaf 35738221977629))) (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 68723570810909) (leaf 103916399665325)))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (leaf 9298023808194401697948))) (.fork (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244527))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471)))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))) (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 8412670172895966150788) (leaf 70)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 48933166964805))))) (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 51132727140427)))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62127843418129))) (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556881) (leaf 123709085524113))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203)))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 134705007206549))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))) (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769369)))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150562459341049888920)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 138003542139083) (.fork (leaf 121510733373595) (leaf 122610245066955)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725718605909)) (.fork (leaf 68725718605853) (leaf 68725718556701)))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 9298154428528259072156))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 1843297)))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332287299617)) (.fork (leaf 141302345490653) (leaf 141302345490649))) (.fork (.fork (leaf 141302345490641) (leaf 141302345490593)) (.fork (leaf 141302345474265) (leaf 141302345474257))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 141302345375905))) (.fork (.fork (leaf 8302034753247350751392) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930162274341) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)) (.fork (leaf 130307497681093) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (.fork (leaf 9150666052579048063144) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 59930564976683)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (.fork (leaf 130307900350637) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 1974385)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419347153)))) (.fork (.fork (.fork (leaf 141303419314353) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679219))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419)))) (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229)))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956185305))) (.fork (.fork (leaf 141303956185273) (leaf 141303956054201)) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))) (.fork (.fork (leaf 141304224719085) (leaf 141304224719037)) (.fork (leaf 141304224522429) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 141304358953199) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841345)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743041) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304359002361) (leaf 141304359002337)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141304224751841) (leaf 141304224686305))) (.fork (.fork (leaf 141303956250849) (leaf 9482770506747171700928)) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3457297)) (.fork (leaf 3326231) (leaf 3424537)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3326235) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3178789) (leaf 3326245))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3195179))) (.fork (.fork (leaf 3408175) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359035))) (.fork (.fork (leaf 3440955) (leaf 3506491)) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3227973) (leaf 3342661)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3342667))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178833) (leaf 3244369)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3539287) (leaf 3178841)))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3457383))) (.fork (.fork (leaf 3244399) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 67)) (.fork (leaf 195) (leaf 1105931)))) (.fork (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112))))) (.fork (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682)))) (.fork (.fork (.fork (leaf 1695751) (leaf 1695879)) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450))))) (.fork (.fork (.fork (.fork (leaf 1695755) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 95667175669776))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 102264245534736)) (.fork (leaf 13892714512) (leaf 125353990062096))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416)))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))))) (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 98966650126366)))) (.fork (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496))) (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 125355600674856)))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 95669054717996))) (.fork (.fork (leaf 98967589650476) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))))) (.fork (.fork (.fork (.fork (leaf 116559775957036) (leaf 125355869110316)) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 125356003328046) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 12080242740))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 125356405981236) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (.fork (leaf 116560715481146) (leaf 125356808634426)) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (.fork (leaf 139650460008506) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15301640271))))) (.fork (.fork (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [3, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩,⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [15, 9, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 24, 10] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.upC 41 1 [45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.upC 47 0 [43, 39, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 57, 53] (by decide)),(m.upC 61 1 [63, 57, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 17 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 50 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81366276542478,81367350284303,151736094461968,81369497767953,151742536912914,310099059052563,327691245096980,362875617185813,433244361363478,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,332092513292319,340888606314528,464033908625441,340889143185442,464034445496355,393666775060516,464035519238181,94567933251622,94568470122535,367281180872744,376077273894953,376077810765866,393669996810283,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,62015377460,62015639605,57718050870,62013018167,195732667797561,195734815412282,230921334984763,195732665831484,459649822396477,477242008440894,442056560644160,459649820430401,477242006474819,398961164933269543421546565,58794086470,63089053767,55033827400,58794152009,63089512522,63086891083,34536232497912903700557,178141555494990,204530908565583,204529834561616,239718501879889,459650896138322,521224621297747,486039175204948,521223547293781,450852653797462,521227842523223,521223545458776,21745864794,25503961180,29798928478,21206896736,56109797474,59867893860,64162861158,55570829416,32174977212080062009449,477245765029994,490439906529387,472846644777068,490439904563309,543216462696558,208932176760943,490441517404272,486042933760113,552014168559730,486042931925107,490440980271220,490440978436213,481642737930358,552013629591671,34536448719079703908472,525629111111801,543221297156218,512434432610427,525628574109820,508035312357501,543222907768958,525628572143743,543220758188160,239722258862209,244120305373314,525630184984707,521231599505540,525629647851653,525629646016646,31947657351,33021399176,31410196617,33021464715,31947067532,31946543245,31945494670,33020809359,33020285072,33019236497,26576785554,22281818259,66311590036,67385331861,65774129302,65773605015,65772556440,67385397401,66311000218,66310475931,66309427356,67384742045,67384217758,67383169183,60941766816,60940718241,56645750946,302267762492004626020765859,274910391472292,266113224183973,266113223659686,266113222611111,274909317206184,274909316681897,274909315633322,257312835670187,257312834621612,257308539654317,547622564827310,547622564303023,547622563254448,556418657849521,556418657325234,556418656276659,538822176313524,538822175264949,538817880297654,279308438048951,266113761120440,266113760596153,560817778692282,547623100190909,560817241297086,560817240772799,560817239724224,543220758712513,543216463745218,279309511921859,274910928015556,274910927491269,274910926442694,560818852565191,556420268658888,556420268134601,556420267086026,560818315169995,560818314645708,560818313597133,552017925607630,552013630640335,4107749085576597713,30507002302834934255472677865918674,33649887875507965694164,275657520292919820109484245,295012731564574974149791959,2525699939344351588941450088665,218841106616742743149580508,27451673835331179581663,295005647204103767823323362,311907879299243541086212324,23909610725211147210981,2416152807,4026765545,6174249194,10469216491,36780085485,38390698223,40538181873,44833149171,3490025717,4026896631,7248122105,11543089403,37853958397,38390829311,41612054785,45907022083,129756600832260,116561923903749,116561923379462,402469848453383,411265941475592,398071264547081,398071264022794,411266478346507,402469311058188,402469310533901,411265404080398,411265403556111,391704363136410020340699408,391706724319651455163306257,31289353326164871090450,33650536567599693697299,33650680691583862575380,394124871286943072905269525,33945864629959086248214,200133935993111,472847183614232,481643276636441,468448598135066,481643813507355,472846644646172,481642737668381,508035851194654,516831944216863,503637265715488,2525699939344351588937154498849,101210296611,2476167837747515523381427867940,2525699946428766109927489311013,110874169638,86178107687,37635807919851809476907,93181881081063554290827707446968378520659747344686,257527913381994995692802352,276870726549865660946780466,111947714867,110876397877,3733767402735228284338795843897,658865096222756303902982649870322852565307,20203726429766389912307142815322433,295012141304800008190693698,473913975381508598435877187,494455678061052546466844997,2060145022143449308805405741389,117296390357397353511685126152612004619517305622862,2476152119350389026210031046992,2476177510334592010144664064337,113021456722,116243075411,301056917940763964056211797,24989077512599129068293972283920726,291385511383846930658562394,295010370147117758516138332,85080409585223917500413821525277938013,278084965896596592349352287,102286266720,113023684961,2436495720376259463441191375202,297423793991242605182685539,28042366043830084112741,229723062631056051436032358,102284431719,30551231273664879989098,478750269027835068952154475,308304126367774272855937389,2198811231504886504404969623918,113022505327,27747218134252147839345,308303240906006947791933810,470287788290532664729211252,105505984885,470277161668759962972721526,67797605706495997883648211980384342394,301055294375075096216506749,24015571433298488652639064568369535,111948763522,301056475002715806500065669,3050424501049752422387882791302,102286004616,111950074249,4129922732009881355041239863690,102284038539,3773381483992414502928971338124,82956292494,3525797111177821447951515521423,37634727005355653271952,2228539926482603772240298643857,284125610047548079492993427,3723878399419406515654096589204,308303240906033340366393750,10385831768338971542009828030419352,1881880445346907620353327534489,101211345306,302259054529800367040696733,34536232493505190302111,3050428136091370625695795515808,2466237713242430244858865783201,2436495720376259463441191571874,2466273982050450724810612576675,36749283289814641971622,302259202175839138057359784,308303240906033336071000489,37634654943360616010155,114094805420,101209903533,3763492480381408740881655828910,302266581756288516842918319,3525793483219698919142050632112,36602664210315653419442,29856974740725743986936139547644339,29856974740725743986936144111047092,2357267558304590876233798455733,308312391481982579375968694,4120019211105230444888229417399,4594126867935236541,24989077542822864908519858592584126,70456386216624323759461067773664432609,3729382946543309283,3729382946277003749,30506011840789780536712606355067366,111946928615,86177124840,372358007887384040822149610,2050258427971232285393815507441,93911338255031083495073074411840035418754411041266,3050356800613450062417428124147,37635916008439206875639,23041411585044945912668983036088824,2505840915053043721964493345278,3109892780192018727675566035455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1450620873921884020335161631905452399901644999914956758531449992973626504995414811700594103048898355070563271059605792441251666922848373609194848660817255547437374008352520514733648179888363105616136161804402274654628147087778702198656837838386402227738532657513544291321148464841614100429847477382395113534788124024136655982758106512471480477292373749515239033927576619623229879195449345682724978454440922432814086891141997220979373448479979039416049150066914076134470055633425320969779353125651329972734118226706712751756390826470877041156390667663621508190075795051264648655110598523741010343204300182056610465447500397478568711619662601498695084819816090162001078078084771411703354453641111370860525901630216962810712080948217367157033693520884100004108275124491049525467184118158847517460108818045051092650815821936901064860082967001674875199990794498986737656079460833009968802989887099790246308292358248760995486579756942711223306273746936632693239460580628124492117545405470012270914038826704253984224666418661549446161855645642107796643197478170890443437014100705098588276537188717944989413654273576275994587107060069605205387004458221803334009998047693512260418555793341260943613462462697325687420522192496256572889213869852748987575598485297135202067844806928735947109843847612796426232961127071727035339164995056263463345647072382221898275047099729820824086246023726895684985219960151192778468495767434048469185274177985196553458931020262663391279108227331669465277012350974103601859829076919135085710992341111915660103077092256969898848988564109640052208263276114197940836725548536252403150844265167676588011433778590244828423756846632014750402514720103514991960013108081894144890086972664576351820312086250074094179339674638524986075955877741709033809722521712211115873979026892292560021496547805539267620918546908394091239276075699963102310011422620243075007665494429183151044433722204368503622683003647484724792083048029229096157044738033671754718030220755815176955192969930788641548088774407901979196298947181306058222674231251114990625899827263025546278924033370880485607123562680377474285482614739056935189117525323051169234858576226253165920445076152872584235829251773123459345903077301808371336646263239989482091897869745330550707117624777685775329961056143684191860327998477580785215776470155478686140698486665142598626960630453502132215054910317041220994407901956684425152794187391401159016901420182320307139288501382218724363038169287053169704232761437887879651876812959071924179448168390841230290946346854079871319628694807840145679884431776539336890560785846971173850034044003994535092857692662545889937775910171559940171666945308842210236734221528167122610949919846183953184611883995417532560988550417325338889198569615072431195813035552720064589306280057203088313424435124813856066960875731683851076510518965105661965912787332999942049148993774672366281587508918092777957460602508136639014629964963724794553256454151191333060815050867918899924993534240102342126405974789376709062051645114434354760163936783426795532007191160111623864143937425512702329301323856364417861847283287517378213937823824454525915062646106045462143022178529320489940664854139662516317880634153470116843415842463742601523549336708255969488894104724715058434117730905969179568974631936426072496986939133261248206427884894972385766821679224318119855681234634118099866117867778521392294713331546264987853297390827763903371447497318115921684941418192971322779669074708868565415263401082357849599282067711123375472791584977376479054420513341724279740985336442904153972334501602246522614557551791242122627081477349424514577414942053231516627939515174128929787477616862295693341219261074587349953699873402061329653504479896844015949243147875809642579159731942987331118364542600671433248005943909042445528130515419869588853162676153152473362820026003437573026871011204740176336608315466748990821528247298606118043869738121692684963789931125583943414459042788488730265880106134098469208545938687993659028541543507183738114698572644695898926051987219318428440124830174880557938288663099142096973852963857869655569458143011904488043980072341045465398416080721879502668248775475492690955431232967838229389108770667295129581169817106876155500594987010)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [479948568225676996370371073,30551104963943676744234,479958604479581744309408300,70457359891139638563532955323616924207,51628402275420498434459316596499700136859329434066591809442414,3733781910583005487027845075568,116242682484,3773381483992360453135567295093,1938453072505124126963317885607733932200566,84415795537755828520043395091476386429,308312981777792938081489534,30506011848043778176258150432543361,302259497341767518455140994,30506011848043778176258150432543363,22716853402797709424417319644861061,2416735828444972180940004954759,295005647204108173386584712,114097164937,4209150892753042071183292895882,115168154251,37635771961429442105997,2047375332365407694500056957029573159162512,253228318989209752806616308309103350422,195868859424670205243167383,303466651661380148934578840,27585315141253940271372237661835930,3723878398533908723922275439260,3723878398533908688737902826143,30586745259800272914017127693324963,22717170333583424735482398665904804,3763492480676610742045980365477,22068380834827200363113491885986470,102283252391,3773352469772257303688145932968,2436495720376259463445486867113,115169989290,3367345621852282965716307153580,769333010425812441415516566888923868305333928567149399,3763492480381408725488492254040,31289353326164871648089,2292419178002394448254877134422637060821855,213351479155282403686396023352931914593,3763492480381300654491941311331,113021064036,3763492480381408776077034001253,250274651864626600388498284,30551104963943677268850,422945295297547710732320854335574975266716713176433185563255673735,149554945242812321019616943227488113552,36749337333016075899870,87772013681637516649569085969244008818930767783481678119709035071587107754006016750410349372825834495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11194454337837254681504473893801550300715920437279338102231197857332001446166267249315009964389637392937528618626455321202231114508116562839913845623475249270588527558187876041329554492336869689839784054215638204779747655834292600298951248492313393795757163696582023019336154435349715622855471520958333114660757869641826523342636665568823556505318725114556002731229917710278624105462345565331997970599656695947538853646477552882695402024878431992545808115865499696809262819746894785187706194762491109438684308239162035637375475223577564502245679536599938038242504513790116474499304274286620821441448908173580276381490819609487086936685334691102282774841686549186436290966686356653655190464613384711061289173711626867169913259119635681949536361715294856870969401974015948854361042661190015682628560696848562217601665056331336097165164873893754567299784414945694520708014917184318645187008565025604845477628015832873021384499209047035703772287532372887771396010675769890928503384903533911615983044380843346349101389124064672517893121792086661002084473743081095919012330863128840829659777208046636178123614024837206631941929290231658007772148430576428043392109528936376845607650251040496076690495641604471433223758852042723913765360540714487638694129231029748002302425636031247163237349833800210415089296232194586347791818717349723418743662492330163100497325823659328424352937748377916952515337608874626204336106154341020488688823480235257002012347047018514087886270109832855730915380351671492879673998116937332600046218539929974437865549426613867263242943636139258433600634774556045979253767278624926554988343390542391294886396049634668586577013299303510761231101109711134853435314832567330949022915574094718477368926748019774109184381019038804214586433178545243772779208220056489668293603688169549847498389169498340803253428548614905699524623415068792437140584367521002590320356133492827092720187197444586633890364262550880371075833426193272657847215850090259005215289247227450667560798008816433014046399701054146535999365323947526996810348702063630851629737373721985037749901327283810983982546670376843011707804873908048504325788731116334333297911574245442739125323268610377514645999957632463350605428285232665160684369634058570630986681845337630356878696911950972460197343339934878628269997422079651151230030567011600562508897136408224716550587418819887845916302822369373491298990774189930548459887638881485232695293993687335422026416294361306901458550206241944630373896890392892807988501459273236142090880248619742035044090578885033421958826422520014834810815368101830570738884012689812170208228134978347948117926091759208399829026876976256575829061067642376955008293151250436083131466757731283670045513987702173414197346910319605924952316164479721560521927916088710385116214463143928556189443262190287397154863453291147223881200215894781244331863484227093941528469864762003017216168517289322448766626037823890448191070294237267119095074225818600158524842107618194)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [295010370093037178250171409,257527470516024240295744530,4209121870120538982411681272853,3050424501787622185336264856600,33650104151658132509722,2476177510334501825987165656091,305885979580639835958940700,305885979562621034839184413,114094019615,305894981663805400258057248,113020539937,295005647186089369313842212,24015403004543193405159708329284645,302259497341767517918794790,2476107384224474260752938898471,305885979634683029876970539,2416716485041508486718147040307,4169536812676645655884194386997,37339633152170875229239,3723878399419406482655862363193,162184314905398927747515689559831188541,372366714822651027402134591,2466273982050450731412783043658,116241765451,2268163677375189243215510410316,305895129976429694563030094,34831632655246777521232,1904769038951413483430173571847436336856757523898622188079764048808857191020663892,3050424501049698372594478257238,111949288535,2466271563903663596975080739928,276877368242553078756578396,3733767407458171298338078069857,297428516934256594264888431,3723878399124258614864468776050,32470161148251430589556,2228553225847625515833628431478,2047375332365407684828060050160025454384248,454574999821002989960434810,304682956502802060767794300,696981374102783361978372380764608531010686,3763492480381354750475570648199,114096772232,5709649632596505552877699659038353708949836937,2436495720376259463439580763274,19959772940113096557003625862894732,2436495720228595412469614744717,23909826915584906826895,297423793991242611088888976,302267467254038449236808850,37487134778853996598420,295011108088938300936131733,33649779844097590301847,36601258895891119215769,20284846164662158320711406885868700,23909718829193849738398,34684040540910610683040,4540129834176255138,23909772878986988360867,32321614270791040504997,295009779797257605867541670,37191554706249824998568,32026394321216353146026,37486702611429177889964,470287197922664710911759534,459410703171527897864082608,3723878398533872701722326570163,30506011840789780536690616122512564,4129922732009881355036944897206,3773396000105323967916474635447,3773395998924588214418801169594,3464762923568616599897167545359939519116240684587058422197049061446843,3464771153100419091149797267998219820196816471437754636392601354147005,3464748113022872073614361373347622287214725556480337014174370346472638,3464748115835626727115114280918640008028865095215425036732116094588095,422940876217946954250691440061029974480649247305901671264430232770,3464749760134857900513848562351572474272772387850427907565275925353667,3464762924171316470162185802105032933076812249737352976204182714225860,3464731657977495047918645431943118047399357996841940817436361022674117,3464762923568616599904840830451016076660415433572015189434102883194055,85080409446555291025279223808734008520,32174472690159777060041,32174472690159508329674,30108185147923100734667,32173968282603196323020,32174472685761461818573,27451601799733551109326,34535655966782998516943,33945143970446965806288,34535439789602838222033,29517817271173190390994,31583672463447323907283,29517817253581004346580,30107896891158669956309,308303831273912288226481368,360275537912893099765470425,340930363831959589640279258,442485446296811935570007259,336094070185633119124133084,319167042135229309839873245,28383337897848488326062517525660744659710368916286034925482483875826275551,308303831273901293110203616,406213243949297436000261346,297422908529495076428682467,1238086331854510674207962862820,297423793973223807016080614,1267801729533547841065361478887,30911660032861337989466484223644904,493256788495342665231176937,493257378863210619048629482,4278463442890525758129441543403,4209138803052015969734732485869,113023030510,105504937199,475112864947218479671547121,475123491568991181428036851,106579530996,109799380213,109799249142,109799707895,422941679686981057828743863129684988059758879514122489899225355512,422941679686981057828743863129684987980530716999858152305681405177,422941679686981057828743863129684987841881432599895561516979492090,422941679686981057828743863129685555977131302075177402621454357755,422941679686981057828743863129684987643752997579619182971508331772,422941679686981057828743863129684987921109595114159899110523442429,422941679686981057828743863129684987940916635742725983508909430014,422941679686981057828743863131679803619000748917941592156900594943,422941679686981057828743863129684987861688473228461645915365479680,3464738239995748825733069726758380751494670164310171022757303623259393,3464738239995748825733069726791054504859059181382019504110456577889538,3464738240598522273739327911597481838232530298790180325875216120976643,3464771151894872231054413717637604554498630666879266577348346499732740,3464738239995748825733069860644526356879413169335055119521587487741189,3464738239995748825733069726823721612083469273874503466437100465722630,3464761278867528303818160787822509210395541349342187077615971250115847,3464767860885757588642329407699239439797600894366906744104221416527112,422941679686981057828743863132344417616893206854393495687040767241,3464738239995748825733069726758379421942155825735871392167087053739274,30255578934535570724107,34682797512225863111948,4863988760683451663,51628402230519879087865946071255186266824777546431928036398354,51628402230519879087865944741053634820933624462275399694325013,32470161148247404025111,3723877189607998938343701517593,2505892906980683557664488035611,295012731618629172310709534,19797969280834683930549271726265631,272040779628483008852366624,3464723423825255215004040003533162188103929019124806892102680438543652,24795342688717003560234,2545499732174068760676978529581,285340734711818984811042094,422940876217946954250691440061030867124549254893627253325732681007,285340734711818994744169776,302264663006639271734514995,15603912434870417850074006888965172645455365916359457313916762885870172132374981023035,127827554252944273343716379314252744608531020970407282080793080586152252222835627167487293,4576066273292424511,3733781919733761615448401384768,3464731657977642128579548964975563148544442032902878501870500060239169,162184964378319165392880931968048698693,3464738239995405510812224651563175399953489338516644535565623992685894,26043881732822558899625518589285703,308312981777792936201655624,3169321156518168458377012188489,140911798570541065353197898586057905482,30831778316589461103425851427263824,256314706512447436019897681,183777976401605026627982674,985569401844455815519437033942364267124052,232515751838598752456213795994620025593544235112463802753501610804703893820760,2525699944067294602927847085401,167502525477800362327216208234809529692,232514647343480653354945404963230740839390250255240683478024104529082597676382,460619628919076135833965919,2347406355559875410397355840864,302267467019816075650635106,32174472685761461917027,1377629194593401295419422526826369738511719,3723878398533872701730917553512,268409573888093161519682922,35569592490168375711084,232514868320688447168836445568815615711903193985814457436660197426313688946030,2476164203885642158507327034735,2525624985795799388758018594162,19797899951356633096873553030190455,422939871072418848757047033328342753313187981484242143992624354680,422945898536886334765899701681485114714003494401519503625486767482,2476109802223759500195002422651,308312391481982578569745788,422939871072418852045916388170396879601840436342054191506251486590,252563705030938630862968020451947222399,1904769038509580392538258072474149014197747592243665744283181005388124755313202560,127827554252944273343716379314252818168316982533072477963889492299776806533067528326780294,15603897608054468241035106541868926190364863478968857085208666114372128157303751742931,2476167837747515523384649094612,127827432821311693286040407947536471922077280574740474214614351298103301124337418183284210,26714110365535969744372,1388510254398919814741739434559405376673272,8252272190535439706064108796560559693687068154,37635879973039207880188,10081123870227360252546062344290322496143758847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 326759963046356141564233053241542643844633976668907399002342933985337895769568869411941635424322345269176960014720811768497729683911091217981733099643519335041179089175115563125143856164386295156579066817389290769498200644525016193633229826017156433008482842515783953643263223878744069410759049969210682733930566100081480575309084860882946749412318393606770037523009106451390341068991020056443904716209560503114948019289694435324214238240280982865044631346111138944404406172698497080413272992556703046747005511341479448403262102144646691797240930565973747095919909447889378804776600103926919451453113027143048037416278784709449996733515079530445533531803294868239387234562567823195570425333894992454311725159436343120020538694897942229748804383703201542866227716735484238269421953924802322881948658334699903875839017843474053551094498069379708110553457123370476355805384933616908824451574251344778295172609430502725606702099706520700372325901603867985000604805968932110134157059513364861079963537701097410585786695263366865336828730728581994330387892236531819572781006168256763582729158763391813713589775188597646358141858787132316880237289592405433615664118630420711815378570619904968974078094633034761020708579691206060742984595405255120469808950841009432134909771038856986468403770176300930417814239622930326342475837343553594997020610307860727366037651124754988716291940507713503382068698957371571900234365515354220297255436567241792230027146263292275242238705185785938552422016116406407576685436266853450288465945956577655804459328644756524920392688584712101899443240379429124313461634132251853165573741687054019224141792096769991333335482954854784549588995615632381859463118776173713864977494960167789491549529398924970239028723190168890627181073788663363407337104653196813066928375321796579107602481698167455273135067754388799145804767615247374837166949596180138422008724637841879471884210243925241104389839489465829876380944221967079304597515477643106801192183598447905383423345055612246864249336977355398079863006074008542949083638195976900626529122768546778197963952431532692728524961723950963589666823137117506289540562115555974443064057567456645190200803914133928360979169614226620634177734290515882974876162431119747143838902007957352262567346769943849702379130568944764831006096994736261640461179293911955172381877561028659427813866146958111909262430415574099820347648438672513093193094324113039370665017219740479254003275482183647438454172881191583347728952374508989938850857161934008088081591910408610572644635043400311571694352841357943973031041443097093591146509556873001082328102803129286139148992438515347575231686034379181844682765897019940916680736102325476729560999905210220841001367443087158547682580542018779913752227229551559943925840222663286618370244497129910626137262027637486985884748406571618078438934281531933800896878882446724752983471929229298195067260921776418307264477297826122059104764146836211410574200433894571772680335305767274229899221131762236471649467205551759356276938700546683891098230175386252114108055102957056435815233253291943186607858307064951718713792555690427855569461223782476514677233114999581955560870475392734460291257791605724559378293827395895221311655556127398504970855041989623261328651515277537509829723813996639898856771235833660454741772744147876802686893779116882126765268576218501154850704611741974036106286643344759787758887107919017926800415848154516869445046518785142229007377462541761432534353573290487448645011162579009265969186149567581247102713401082112292582083852479898101772887123297463265981998427959703376104454482040037426005851584445839629715288927191275385918319801296323036400060825717009739069522153)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2436525944407211570107343935024,3464731657977421476160062456263160139519394417755629713804472735405628,264782796933714012697237054,308303831273901288814614092,295012731564508993519982157,170825595427642525089939519466132608592,422944692818434643542134710126945741891426943695580677558143718995,15603905024176264950069657268933966009513861237917810611412469726452135118716655277655,295011403164785897793787481,287752387290192794472388189,257527913490109977001727602,2436538037502888989452999005869,28383189588521932687492364345565075098828022617580598699259022936323823278,277154422952952319775224271699651991218,85080409446555290287337396666022631092,83315049540807017343475755662341385107510759036624,91546621649,3060342538067312729345789695698,696978715322273223973710376501422668945108,3763492480676610673863373526741,469073843767443327503439574,102285612759,31583672470044662273757,4159633292952730481638818846432,279289906678997778231400162,422939871072418851680540957051622351836601206003231700911232292584,36601637270827585771242,37191933081186291554028,163513705180270131314024230653755332333,17769470778161000238398614088029935,297423793973217209137469168,32173968282603196487409,36306615475246240863988,275660472618516385813927670,422942282509447971133639921449644358296801707458916213027626718968,3060328028448395935792596391674,232516745622669531816840785985188577741179208705539038132006392933953980765949,304674690433802034132424446,26043881727984345999176293940336388,3050424501049698372588841572102,470287197976725500236961544,357857391305911442713319178,28383418784271512343517449166202699114168875303058517788812985095569708811,4040787420632753455921579235085,83086567542033778560863185592665511697,28383378327897068646154198040295397727034832805007496156600572563313039123,3733781917667456045622029195028,287759176754980183470413590,2069121502376488532258625379062502541661977,4107742508908418842,3464731657977495009007625839645158753144453010603621702116812998481691,213351479155282403243602101392794982172,85080896432399607344587011642351163168,45677323562231731524274072920384882694458347558689,232516635208207957304962686594039529743447255983592614008388895511400137266978,37045314008291889780516,295012731672674566862411558,2228558065830944903022669633320,32911838036754411624234,2337507670653596706381431478060,696981374102783328122250460749541778822964,276877220776704463463421752,1904769037846945317048408567909327460259061622460442476952338959542528767599482683,85080409585200949090504828480282990404,2297893588806168727225953851205,1388516896887678726222996641882120607733577,299849025210844260129281866,1350402617231220314772453588674158735267659,20365995605281247586097345128961870,631633201055779883844005971854961755232080,275662538654002191240337234,1350403942564537833399225782042702287705939,276876482852898336196400980,37487080986365644445526,28383310919801271044826596843920977712725863457339825168467984087664990040,85080734133499023252970383310096471902,20122596786517113258000764537804643,1361255759516408360197053730528824851634021,947429195426357972899016057920064030119784,232513653397617277873637359178883702669199837346231360042285360184816340735849,28383014287977294411014583088903290161253246442149118007399358436364687212,27452052210267646138222,24096770406033785638477357816878963,143572851136438699122156981934696306548,256315592694814884812986231,1904761801062291294081246879851161323017586021821884082239515391066098157724014457,696978714185903634628921937929201616295802,51628941767730602722982988931992292689907330838643166612985724,27451889966313866499966,34831632655242214119296,275662537915365662125954945,277154422952952319775224271699652515715,32764840562511371802501,230931840426270136929818503,28189921929233952085897,297428959638095568348845964,1372184672503439754331684607323863545419668,20447154954256206821151155791468439,286547741313379242513242015,15603927253544184098773597751765867731095096119740776723375380174450097472958280669089,85080409585228759254296400410623383462,1372184672503469469728330842999769879418791,696981374102832883207163850541287111137194,28042438110221288937392,214004663324583528757729203,1361287663909043520254777381361671472125877,4120019202840044132796371834806,3060342529211758617482721499063,2357263929903800535059519707065,227305653569584767202826171,2476166622032429292946103637949,25962752021863400093072132722431934,28383176108548599749717552237992697894900308457396606940566437908880201664,210378477368560881979758529,1904774466815997452707872706039566808538578160945681709288001679232397905824225221,168822178809387606603971444087015479239,696981373615926269470915442552304879704011,1904761801062291294081246879914020874483641628405652597211889259862159007153035212,45676966728519847455252540986664868638207768664014,15603912417677670248698600449490061526928975488683074067872768532537326023588598159311,696981374102783355926363648201103472465872,85080734133492979066594167933251491800,28383176116776926177063036752321918839810986135951783582652430624943413209,232514205631665086792141694508460351634098802435159739338039884464855989524444,19959772940112653781115855713048541,2416720116099134423836301367262,3060342538067312797528396535775,85080734113695610434880810926969329633,232516414446671508501653283378749940293571389337834711709971633495096463103970,259947093583189105867266020,461828554846816746537981926,2357324384901914691888170342375,422940876217946951327286670309905372796723807517373556751250397160,28383418784269704366578157225029276125074739711291026861049433485202069481,3050424501049752422387882268650,502932032605588156948682731,291386101481408735602808813,20690514167402745472228194331531246,307098446706524521676904432,307090477604956506113710066,3464723423825255232962972123055297246990808243542492637647973666166771,3892234614885201898028365322229,273244834714925284021344246,168167626293139806569753700024512583671,168167626213903181131345639724951934969,4050661917871631396599383660539,3050424501049698372587767830524,18243686523783619772771096405295234879666198527]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 998577738152953538527283075919232635343980437207478509834718407292750944387821269324718046768422079052071170936032908835374513776903556308050981841248661816065819591565371571502508656812744957200741003375234262408034382042847853322372635064492803582020284691315488043582939728771142316274611688895932529939516391204197555417557199677198101196836071101279000446688958649000548117556542928528210513346592052201476996367602751876578892525972733747670044088309812450367235282760154952170160273050628308884985756705718563075112642921370389570748800706553066081194280208270207537540724485962439065965983802461499007227000222136105764536766413082983932380461862350344998302883417347755628297794883504929428621631039936118004450725976170527628704563067280567939308984562003182116597301293685538070381513302308731965925987357638993971978685510676867473963471753748266027243877272066706063141596263528287140314777387710935817166673990901591857565022287487511761436202195258381297758656317881065864225553095567284184766071003623111559488395926186663968996054668222406538043596424129765633499328775096806354990728098801751689926074194454031862598759840517015211607676551095381787886290999082027237340018244710875451708439487912028175801288368573288435055468080686593142112973199773415425382259406496094223166472574859147075669416022213350633050894843682099084226236893543247445143441016037992920013438110701198755501106547952230830238613843748157085632935131907356413584615729216037467397067500084156372649432073195912807515822864327029688712682377303413011836836728570517819413899971120127961418211368273862692080547512325495948488655023105864303892794831359429061640568495833323433031992754979691177425985902726808131484115867585194096720120309974028917020480627958392820780441263334554084574882757304689135302084985160787468837673165705016308604899578033730118405840618319431459066870093504798926692415964333856226413257962073858553753544368878992040395772368086512338086449814256547100548604747491598926761472921034935811188187329226391858613480787274588900075675722919397892346122214386774728678805649059706337667834806400505823744422858280101878040699352121524628855927819848609547421802900903392496824584087990230423007386591575968802796547368472387511238130306324810261276869408541874373781728926846370221754312238410624319855682513077067667141819300042987939233981867356899468673901129065832505655430422866839280647448886676132380060671996014841390035423934798294143212744459464808783944467182856055389839068062610634249087634702749476821365376437089662217914154050097167674646580762765801592305079290637170714219871555728290174438990649489297797134915119791943806603134847370354931756896702272546222432308537395131174304928839257739260384731120314213727808190851435302755864911288196100264693727661654379701943652782737340590574873952919733021943909429776974634817373068538451963279081498378571183035506175145969673502391092792828673541180079307446582381390520477777563334052302682598207123953528793217024549708316646728502350452013391030689355165329774511413632044204498300950386878827269632793935948829223874580966449124698134383098694920324549225726654012933985863569880113646609734470114824893121030925720719057851327785812754342567391865930465893540849226576795985178782642826749247185740483194160234944637916721729209823335872501824607675368218603345855359213820570447030731584008565827492013103137892)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [18243686561005654557808087485114705637470836737,3773395991840137655824617052162,24989077562165678022353925388408835,37634727000958949562373,3423140386208716807,37193104124854432077834,10142403264407387126731452154419211,1372183346196101045192788552156612883388432,32617194547928806299665,422940876217955930793346431377436357907488177519927014141933295634,15416493386690639870343116580034582,261155133526676654541412376,31288920883831541241882,304676020545159103629891612,20365421138231644363140675460995102,3464771153100419091147968919053362458400221360017073884107256313583647,23909772878988867475488,3464772800814172854402250356174727390831094094589074356510195222222882,35273309543754053523491,3763492480381408725489834432548,3723877189608053051911195858982,2227012519653604516969650643044061765900327,34535439789602838321192,36602447894566155884587,3773352469772257303688146196524,19797493857452180447155474391046192,37634781048553328580673,3050435381382074904257051629671,696941492232277942986023552320022304397417,36749337333015270103146,696981374102783336583550101968689448753259,51628402230519878954061473550762242766117474060701316171077789,3464723423825255197042915363940643874763979055357932813265373303314591,3763492480381156539303864473760,305885979526585640750291105,44214974365898902536844484252674918008472383723683,2416735833167915194939288623268,4288379048182855850182652729509,85075865751010491825319086883372406950,1904773562742386080608431061179986886502562763896366960376854010711322345635485864,3050387024349290319090063022249,3050387024349290319090063153323,37635789863667294771375,3367345621852282959114673985712,36306507388855183972530,166173459731331928607828339608989145269,297423794045288006176938167,90473404600,19310735829168727630717462821411001,391706724553847431879596218,238184952586128548187150523,3464769506993014777117311061390077770997382275028573505326659327137981,2228552017806835285576793921727,28383405307589790582749141416221888206144517175786607822995675047762237633,2228552017807249618943145875650,2476144861367676229619079420099,2228560480287842803958927628484,272040631477986096472168647,2466271569364566459110237280457,31288416254140858669258,2466202654393805274084086126796,25680714304861597833422,302267762492004611255802063,275661653210286653181663441,305893063778893483495561427,218841106670827709916256468,209168962189961583211583701,232514205631665086590906613106418939124009301561531922898899494487984345880791,36158464879360094443737,295005647204103770776639706,295010370201167567222085851,28383014330761417237643602053720843708377585738829047330843820455038458077,696981373615926269470767868599715203160288,36749301299813494135010,284125314881608709078587619,257528356446190115056556260,33797732162838648166633,85080896432399606901774991719746803949,3723878398533872664338930374895,1677080336669519868840031671797230179326196,28383405287843735796793992707310484746665506461958959325739138065309276406,459410703171492704633395448,6032450261321297753381203911806303882962372311485382793510,28383405281260110629464909548415066054343763279425493660211035819079538999,297422908529501671079778680,3464771150086723574432182559822940274809079225517632363120881478572457,3050387024349290319086305057194,307103907429376819135781306,28383405261510439521763410787600739639195509750794796052576835686779230719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6026875234495204357169670144611049143159113148774358384910872205753944880887162022959338263583770197621339915284267502122250459995240370201676944974928682309395990060596454711606979898940890220419031784735759614326775849979771760571669325176838982424348584776428016309373859259589992124229174068859357208974293090442689203401665356244938963942751465091179882099789237269027085387866323468829985342179275095976837081757016196388001658898721879404351255485867339382680216346045076565574657400884715972348078368304926290476468218599909756085644952653539835676213215509402447183586808665774654295214350730394369149097974431185471758950084460081487320709020078795120718686675509579055733466825604501111015184409589852005122824489936217605261308680725505589653295661438722303930342199030801014779811986974502303837314824647541975173566531114920825455964534340661957801806537319998616902397054888408655851707029941896842203055211099322809101262580515739167958052276846167047940366952380152084964243098677452152285059975203332796639866509871975265334987486503324501534731037781454167003313529440572416598085384122344198652006782413341317667652021016536988453286585232430354136319283498092391593421252051901529832587508222984350144603775980735357872029912584132506093578021660041947368035982648231620333847480104359297128317905223799917356836567487992236005405378045346951970433538287003971999382016618793632729952223385409400213049072607408080020720423213067118107946175272440894693768847708700225430605989978201527505240913702958339616910446337263264953622909318656218097381129858512889872701888751311840570073752136882073202898245357391274684646572137067721930201019131152863365803288345099828433049895083942641630302732843876583729850408986261938892219313855312094976415818972400516038984364789857423772816421627163648844368522601565265332900304615899467804142990400537992243112293667435127196894245490750512852937415070619716432572084264857309232872156386022390272620689450191048499773114186150255409462487794195990871693315959995598077400553746411935683774314611760625771840568232412912585615218155319556409702590898548810556547024677985968688808078263367648649468472584499886364603383214402109153736993844258312965424874516894273675214426754570171116021498550914947519042339144416270715373829510308759042009849907491854505460759449752586461444151642409753965754686015150172672359070280697899334933163982097426438365020283002218093379433565027320639635705055233432301903580315658225355171447871101555935807315746244304085900962886130840841790571819004329481186768241873628803866499152505945900994183936103703770585738884516174530622083975981727469116416728610276282431704264258836527132213526163924097477999660595182870031178632837389920900678675059221726121156457188581393091575384770013323990193972200306473805299625914017769870448217187251903614597907723902852539634796417697692176432405160223365109326098140910345623732125803297893502645073057474069932089172718965574170781725117565108176231785359129880151104219715107914331089686865534853774246688186945909458082221106790940642698993804074556434259254469164248875136375924697115635493089827463893960166475337)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723878398533602450560311925261,196734181740043683186037375757038950926,25962752079892577376412470936082959,422945697032070748832053535128654007659012676288808318093776296731,275662981718087338233830178,27894846130026611874596,3644650234838800546445638769446,3763492480380742148762907876135,2545513031981398008878019091243,1904759991037793508994511448116166970877034515331917572039245579488197258593082163,1047158847923870715053155744983798622013595952575621596749821979988505100259435307024547486519,232516966465057839610837636061775486533848706774022810196020788992013641882499,2525669721363427097910100859785,308312391481989175639513994,28189921856644709292940,34156845574283226997105035301395344,10385831803404314033131170755812249,297423793973217213431913374,34156845574283226654767691946826656,276871759855834540557343649,3723878398533818590357076351907,25962752021863400093072132722695076,37192869922289237236648,167502849718980486744330760406608812972,33797822254624552360878,10142403264407387631154403240319922,2931567749578026543114636860340,20284826335851861729320266833140661,3109912127876189892110710283190,85080734083975374691255843334925360055,27585225980556892053241351174396856,3882326258719940343936451812282,32616690140372225661884,422942885233814200927976008957263483827280803872435517315762527168,33945143977044304174017,163513705180270131314024230651876187075,37488324131594596031431,3297028587833334728,51628402230519879310873396725386013411677363901626605504469961,4594082886394813386,3927605124642085835,3464749760938228821968602149986615632556804303922993203475714075958220,275660471844029208750070733,35126834603619243170766,422945496459108249159828010423593153267505997902746427125725567951,31436639006588096060370,37340461887071689808851,3464723423825255197042915363891639890857374454329524610277547980004308,37634745028553745963989,301056326888280691521788889,305895129976440694243204058,308308554216915279507200987,308303831273890294772243420,272039746358481350119562205,3464759633764803594339184184994499636885384644925623654036643662175198,272040041236183747312163807,459410703171527889005485026,308312390563164690628418531,301055737187024657055357924,264782796915679820830972901,454574999820965605759785958,411053227052551430178741225,2436495720228649453464509324266,2416735833905839001066553908203,2486073775323033812326495165420,2169124850849731419436969729005,2446459694656197445091262077934,1881896165367509749794790808559,2525696320241621097392370752496,24989127030200700483504968248892401,232515751622846768681923666856926657412643169667759714555160986611896309160946,4129922732009214690340228733939,232516303910895109898937185228471091686585197878928726675946228093752053767156,19797890003100454939208970683390965,20852654580225308662357477175204854,20528274684314353165447461222390775,1904773561196340972449581835145840652723586530822665329224045810884004993806801912,1904766324853439134204855304684292253779239998374198302254385161404964605434698745,10304702164991478743359784409111546,33832327020622881016240913838644219,20608176124192823071773857920719868,10385831800987052239343518724791293,20284846158609854566378692655389694,232516966667282130620183838046312621638932642182215691743336767654279492049919]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7914959334828132797151176293476996808431102782339710255776137860399255137119215102786024770237986510058918134560562018932200318058705564513220532572214189993272968570815530938514564058841162426219763539578842917486138556253566352892963772527622501389098791514940931079072312133384175359524390373004085927400897759248200673523910965046919810983575159733242166816912331639138829856061938749769626208674148254347592685995435272358061304072727085901694720122633315903843054630224711866469776243663980265479988391251303874545974855006274515573325540685556441350343464546739076750753606792805459842052354324174053082459393705019231250655390418738195367922781228945799969173918582717687031014026406556191044497197370994134241888404022878873802978065791405757792258636545797576253475174151417578947843367762685302309414221801921345451076572735128735079660884914984350203264945955011133213208588811724649878602852321654748565655864778331784801398941513865563905280558122471135860334815450460031078336186696464388438733121918450002485696457290360226260031069415080944991454826905431107925631298464941710917237315491211258095820790602562196708100091252508879624797323970056105496676986003372974067802886858140234923737838100824333727537863879851017724906231652386338247571272334027903143830235848453254181974885975739661174766566653662308115254988976601350834556278085001983411514791809647674848288625627335877711495736003653375305634367882840323101539749985624008952896425877802378700928504552743623719838773190411526970291118536628002575250776514865799915855995137215792765793753426107485620542230357330288615008993652756494118012769778395916356475578623790316287130130937399115656059683091781034022706529044050811703084493861459902203507335927793293952772902837240074581925629550944527686810264926693648685649816324639982343237389334114255527546043393290537619372460490186971375624882726949254848567383395145577195570114979817995464229453292984731865103634241303743633535754396669158268792148929199654379332016138231414930150744755352343463624795903577063759252864954745917217912003629687125415624211940895812050439236454691570118655110494444817175909985452788551608048181277424862398823146074508492794321704210799967206694966855184555047143111553232210232644162404498890018644771630503838134504413007420087747770472384718323441326171886914467273453402260953456791603113176670863209038474581348505528525949788102546340588186268040743822709405658146356753166245327369294008875479259711122584092419964588742356661060993006545360965063554781495006980539766677731449245536384637890104451980935365006918167563162514862853029056559364332478136391444067223237697199071052949150976662849206294542097877844229816109494416587757574143250610762727644758798759878991101670224001850666304439212242373449813063857338818587451034631609378897646987934557015125172735225810175158662267877968736238391523329079842517497387383828134441905548739254175415879472280371225868257633724915041997910196969344095188452862376184867219604036187634626228099349000065553550036658073541885071235488856556832366764564261567297952357683566313579713165636026220542006682202552401407451160880570011196504102241031181554363875679049992938403096577609664602664232300844051383988128936)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10304702164991035931339861804751872,85080409585220290722954977637754510337,19960169089388443691848181800868866,249923746626636680276808656936198347779,696978714916565619247322701264044680158212,83086648750910034172654521025814076421,85080734143368688774363780433075674118,166172810535768285987940306368754326535,115652977957319088488649421132820257800,169496691514600756586147933799960255497,85080734004719403193737504735049456650,232516304045701425855521369772947617981269868639693207073351889178698925906955,5575801602602520441315007444661238847437478924,305890702577699229794442253,5397422868256819611862672924888558211942718478,305892915610443749014707215,37339633152170874706962,226095842306254599969643543,15603867963470372093790570761451298687228576479372442574895238710746542152258279087131,2337478649939951478593531976732,2268132247813176961412035648541,305886274782577213576649759,85077488393296385530404268844738583585,3464769504581700368596868683492633621625368789201784383510546389834786,127827250555289915286538075147566511782230171313277128910155518125550609293434774627458083,2228535090779325331316591238181,1904778085208317737365107348369545102653546827818368043960622111148455662881512487,696981374102476294812810630452874029472808,696978714916070380360382073191302124805173,305886274782577214113618998,28383014287977294411035538465156179727813661568094866100062282442379009080,1881890119114936044385561156694,2060143812922481788996877982960,308312981777799533271424241,3464723423825426881445573057859112574582492107481266938480130857377118,1743228743095197694121862143331,37488323869906533653862,224885586339236506185407849,15416483465034370167817678453906797,37488251812312495725934,3773395998924552176819246734703,3464730012874868400202660437656736181094778214993705602588357272968560,422939871072418849853173244992966248443042030466798219874416729457,207960035433521264924695922,307104350925728376260304244,224884996908126075786665333,272038565226472660842093942,307094609207254655270034807,3464771153100419100129263327759287349640256083646597509158650898193784,2505874764828293120124231490938,422939871072418849853173244992966248443042030466798219874416729467,430393531643407235837730173,305894244640800547561446783,19797890041790804217986280237178242,25680462072496139050372,232514868320688447168836445568815615728240070992527519631011164883845284535686,3050430545531222493145038888330,1904769037846945318694516070276131777726463313071019174738952974069557302123208077,3464723428043688287484922670511193126118588509337813161127014950673807,299849025319003227543575952,30911541116865416832086569659440529,2416745504574472111972686405010,696981374102545613409348063619647491841428,217632032502421442363006357,2436525943521749829174854393238,276871169560024181851692439,232516303910898401510653594237676754953186097207874668093503617922026064223640,295005647258153567937764761,85080409416844729344488270072202435996,631635859755516942799583328910709858901405,37634727007558166060446,3050424501787622185336264334752,3464769506992916676441108009616806320763171105883123580742249242074530,32322569069099636366755,3819448340680711589,25680894486230087540138,3179155757435102593695609920940,3464723423825255215004040003544057871121381137254198935648788699585966,307100808070002313457343920,307103760629918017554521522,37486918810581583502773,25680894418060366618039,275666375793045653396037050,2003751402991008639111279139738506539572668,307100808394204299137097149,224882634734039935377251774,307103759873300073130466752,308312981777786339131891137,2139381647728746745968543931843,225993748123297664182642430146966756804,3050356800613450073411470663110,3050424501049698372592063323592,305885831898583260891946441,138859426403806446360785379593646346174688967302602,12667846962434668445791533292239221499156078036,276871759909884336914472408,301050276284162521898819033,422939871072418847295277754381302967239624929100668917855119842778,422939871072430825397901793844915678151880885087348442654497414624,2238421687165529787589800861154,2416716485631804297076852039139,4715937149542869652472003334462276348409393795603154075868014871742297340120073159847922829448866069460917759]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 26315120300769550067587180967857372424003050539585366692423402820947561150161782930078098978409042415007479708053098471007831859529708451616842349307303353120714046512861265079888850786236492401269437276479029646360131509135999708182172701098990891703183192219405534567466678099318717659866107529350000975875146723288838998809635881583512866981339624972822847402005354116684076110780175746328266517853885024385696541598688918860219643199627800243116680410401645020264797123902648019641493262019878360911271490000115880649213959899513590916616547382708519153107110227997722677528145988408996887953969564650519011704829016543563434239524444081083758362915276471133322361458077398389374262127158580263190075540952493451962930786707149571902505157731438294330450688303903442966962544573371703408710727923394784366457559251424233048239436584436639945846456754591001059467372659524747078003635157443484496629861840288634050272216644500798526983617434884599193607499209366392278700244590046069464106958469203111741086027400098355032547148947631769186777292164648199011855902403314126131335270079402438015303831065779286394183803598075952174477433229975884666186836489757208105754632547753394953947439381554434357804211175589561559966235133469954591711969198609609221338489582866271983834689664679703174343110146033803130054564047168694282340859647553881222220684954487662579533831150722392020487830784681996953719583530017201042395095296421480126892032458765538352414824438436766074068460994738100250705014753667584862055971886122741956563615262921628429585896418149705834905985140083233649404753645704423701168615787448469813939736142535778425948847650608657562117850252914956492880866251573046799151779942472523422511416367425099194951639321665534421527694139337232141449234891116106724397375485575551838998194300096586037900146579051413351163743881352130897098982928876573557859509788554699706097118249022068454192160007826071514165963035423868146069017354142607683989150606607328917316514314901738658978544477791127681540245261259084669328496644339834460481853064133766022044026207373180915991398709547607299224133571867083525123773787456104670996729324770920687047212475922727469464352558744281539620750490089384314436728218487156153943996397194397933560840467405151837085099833687061664210074803401731682135989495023910317019665616069176846894447697640673395851147944850234038520328952531501602678936285146865469794837073865374640444733920442555994661098917551282550835968312581240339402464607255636203346245789834993967055888057448407593496234329839833917119507280051813809854335091191704148264482851799792366339656475524616859528632606889311155029190567590001521582598050623376328379567656828122316492464929786994662108536947413017506547627520499583450257036577821501189588004397291669736972121731558740067322549730977436052297100203851225000629945267763147135687967986027809704157702218959064360713060756437254427825591763883781961163428575451639341096552828361506922249169889441582372539959329370421655598731875528963714530458408721191023372811013866920616616500661159708326465877810102194558162147664809869717152239366370561930811237648062768158797470613509949182016329405134864045286790657892274869162212137663458258661462096818915843643668852732329981284950209862592783286)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [696981373372557189079511717144487114219071,232516966532480749971258785599648675154150363615491774224464744963851594669768,297423793973217179340611292,2476107384224474260752938999517,296214573077765996479422175,2525699947904541684425098731232,272041074794286012172902114,1047158847923870715053155340581306199445956279075393164924878659303114867155192573020842401510,1339504275108472122020302664357401525591911,422939871072433818553165844553299254225799758232566661312116269024,1904773560422846564997010463322077962202545944930822182356844075905603167633448954,51629113407228256297792604508764151421118060167105204625711101,3464772795590815008014335647841899902596735429985912487578749184090111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 760918868766160355446542486130711001941867376824738542300738898328191484689076182641021297544422808362191050953945362987477109085094091843038224585344723153906304617661757553566587524988358050074079519239806897162290961096605017050847378054713235740541060881734562892003969420167436790942976405582753988033138649892834839513416860050588067923067691781260838144774056554856990053023334838274162252317253858280502810317525391561060343211496526863532084154031019647900792685373695221846642714575170597577063733157749550268087999653065158733110237583047694433200125341847407299536942591999666969864597581388124653734480455028851923867422748119103935893303832552323880773301559216230077455772883952761715575428240976993490681368941872545876673048896493569764179446516184389218317401292672483897993067776313790481198871403916140088285952414483000421753316749230822426650572454724147246607339748610132297281429945458770173985800366798264091702286933983611948818424360967041257079412546124499689936167175864231596144892589286616407522036757228346791304193280012996803715935548316222479641813997177761957537527418519007806294044575818212739532292131242738233672895588747480799619574188509987908379701703378468086612430270904451504773288856484113032970484926964423754950122750799893730080998030338297991572274154238749115844254724388272228713671781934232872740080328464835357368439525319914399910007093282373109205512768858752941851251751948869792958374264926449210081074693305332455887957232497723475519365518793630778171937443750799746681203660167834634488007057917419726023881879474626425740458243440658469932559452120968488060282776322648172121982556623898737741773112935670917472101807551585244628458113034502124836231089164982467939065156454819485127064989032093706839317118876384939775714556754244710188702924587129898390409021205096878676321158351561137468592482016054590542510978728032161366020413208028393420430229069820137079752500546250512332245849747738495147105534474886637071702449634937372544721793088161734595127533551177123744562021578607339814060515299300298733752876727917543875863832782221962839944616954250968300190723859470629907709027768823363194968040955912054519984701571432506283782850871324960792839313862635609261345384859824484185708033394398712587580006402341155386334557556591076296431121143294661255047560113924509322182005751943502828057583696766034664223380052334193495577106362966597158541182993016611139308341297440223139918044115529360477217687120325193992343808710013408894898374167938622352242583479364907083433852373300357087315022942143394903660514460106306768979640405348444079958567344733745680820100836576156389061818562799678655012338959622215514833986256393194779717780308358705805485720917601983670310169296442133341538755306173621199613708924927282012430633002181069524849136548672853415828554638849479222523631256472680)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [304675872088281061843181572,24015492190628864643013307981307910,3464769509805058211990166180122507881514827134142227186114752389488648,186101736938003322226029713788517261321,2525699946428766116524559081484,3464743177313061492885443254567923310813928779587070449681642829029389,163513705180270131314024237252435714071,302259202175839142352953375,11463808170204621850567367361761802826353123360,224886916450593578097123362,28383014287976490892967564255343409097360095083418671370666835567730139179,1904777178925985733473662334845316965423989047872319625055868767968255999770271790,307093872184388361979371575,3050406367162404153156858847288,27389445893480060909144339426238488235380178401903787493740263501106290768,301050571432061099081244753,24795018356958080573523,232516303762554510922469659712637999454029286449655732970288137955744091643988,301049538324314381729177685,11463808170204621850567367361761791831236845662,3437801323762922980910928693978067664709500434269493247899649499603109,3050406367162458202950262366414,3464771150086257668846438147019467834217838022241806509082108264095985,1904769038509566905980294184297066316930525066848958817828496484956785854322221347,134471443490243762224105332146567265596027457282341,24832019504936798711636972711343562290279404156267061313982542678584551716145579893042,2773169452988929417928004313398,232516303910895109697800207487749557551079690778358409541406331530048787358008,3050356800613450073412544405818,2436534410725430145571917635899,295010370147117773816504637,37339579100177643249982,75109576449610175839352382375251353920,4169507788863406813614908383553,307088411101245885639860546,191031531319292801675960643,15603808670683234853919796849564223073576175997922892564155023592993653547841967006023,85080896392761339305894278969364357450,26043881727983903277318524911264076,422945496434576335825611148448446868647534504653485620103635444045,696978715322154330954464206320450073665872,28042221911050895466836,13203337079074303982707580187319912801902928213,146896732600570261931059134124626911574,30107896902154591838555,2505875980691043282784682942867,2436495720228649482054496199060,284124281611710407660216726,168167138960651728249619930630592471449,1904751845761871141138423488718702883110426572265093267563583638249044146464629151,5298052459966173138499363474510628240195516276916552042182329403318688,5244132566631871858910029444336588978848241988071470897220122182820257,5500252059969802936959366087663302721612426604192497129321563578868130,5338492379966899098191363997141184937570603737657253694434941917372835,5244132566631871858910029444336616230212873732178361690751079281500580,5298052459966173138499363474510655491560148021023442835713286501999013,5513732033303378256856699595206785285584613432296876622031158285312422,5351972353300474418088697504684667501542790565761633187144536623817127,15603727120481248388205967630456639877871950213274144586856789293088976932887544930729,5500252059969802936959366087728641589900814010922170205228813819748778,3031252380973730311479122645427680943637622577669318978340320555701720113723154859,1904751845761871141138423782990779842550347633763937867871613275889045515750547884,5298052459966173138499363474575994359605176223070238715659767306428845,1904751845761871141138423488730676966025100437945418997459689801003960834954764718,3031252380973730311479122645427680943637818581642136863213144515325196418968396208,127825732570982386796183280245075356771357883702276002294329487425656341500602846594408882,1904751845761871141138423488730681351065284769238652730448259139942214151606313395,2436487257009934314915255263668,422945496434576335825789570743588725837713036641647963720557437366,422945496434576335825611110333497729670101242678881496850236350968,299840317266700586930938362,295005647258153567938290171,218841106670827722264289789,2436495720228595412470688489982,127825732570982386796183267078828966039065513820124316040240215062568754490241687985791487]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13274030144292266511839028918239304915406142936838818182338016640087515192206658250354618895899512519482358506906955210190190765770930461302682265905147260100794368177401180921888626928174300161594120020717399239680058676737375908377193459900903274434168078891634822541313226427571793267318768938776746099257832267238695050681971349571293413849170711234857564317253257483562747737992371049647714073517678315124955421710547981219212172761400038698881289378436441520245159748710659458503962335116956057937266707617589794538901855953194254260865032431491587564874528202075013199259677170654756275850718653714803678729516581380605165284770454427495724255994221950071737759309237906232505441175864534994771239759330789454223114188534317169397986369587530343727736642420280578013995936334972354774647246496284499736474438185860211758484317657227264690251302600789819017717403529817623551070479500738687888952173368661339358462358860167756810677510871485467187790233952278347648780387100003872194816127587961915848394161847290290733127546735349449650819260100824494375251918237648049325880579278826520197570526255002160118662787248110260200251580354496031371235648748089768734178806224526077800331252449922665732635659506019527568848897145174515747457016186870980518915181558694677788071732981477843106891581196820598689925712525216965095587541504022770635333599361791125397955429763855698219186866444214185334874533838421472139231982732161193519422953687351491129241102930498416952440055969369306320634137316165517460542550630845267248614996658190325594787381520824160365230605680435576149082551139654173644880390030647739256745864830277823329925615317181938968648618060106815516181689612524331381700247024157908887360834846285096433123757710579633964596002914505621389495690324748871180102332846544664332142309873301894383906485886471334764836768985587644448224685735533914121602840514086704563297003173704959026088991198323239396189998195858355180554079643992880905923713890629701785767868449864248732043710490754125342072796582320315764658297562297866543578738370728062744521638142904815184289412780264334565025743958633139848216317689760710411032734187489729874132594465477676032496876029382754777667890874387950828160836787508131942498844049512831189103771749318712987539070676163089683006665308113812519234109633862965184677902957615942988640257675662634740336554834034143906627845167840312758196156512068940943362925686542337057002354539930768547776921402057454491608005500202575558098674996293995529091898396193876142960670871883881362744780588452450394912246079863749360806781403393867576933217498379388641058105857631130340997533652875985886768118978783004121160953314400945924954883409285574143058709343459922522307012128601384109737190191956426979225988257961090528005952958134725410202178827782372332174823814006449520920385399342341899494657131245538510636561767274076499192900455839259011689882636928651006604899440230520468839876831194497551838171557820529898006786516925372342993826279982717920319127373847517251966398848202731302088373317906918270592974243066799023746420300751168004098026099950514597047511067097571555682026798791801555844593852189378436779854408794064977909)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15603727120481248388205965219583614018440302258669175606116246091874298459363070910976,51629088920236369119337293741882047061937735540076095153807973,308312981921908126154990182,15603727120481248388205966826938577882664220562756114866437157818106445496305001308776,308312980876996044913451626,15603727120481248388205966826791425387128647912870836101005665202940377540724995072619,696978715322273227601225777172449145660012,2466273990020326920764349260397,156864157588156575024155727020209414766,140914070745162288867055418536844501615,696941492232277949033013959748589122790000,31732093114755835896433,1822468994720084232015351915124,232513653047103410783498961024500598004298550350488259893378811477643285897846,4040782583748739252703300100728,5351972353300474418088697504684667501542790576643441393298281790120570,3464723423825255232965530018529546771767030978640144759943675404624510,422939871072418851680362551090032564912967648759783295891561947775,3464761277058913741610185217204372489628030295338972617428194141577858,307089591692866598755803779,3464723423825255217997195222982384159543385560789566180535932767707780,422939871072418849853173244992966816350510932713570090398526644870,22433835009961551110791,299847252377682208361980552,37635321559668350362249,10385831793732464285973217432347278,1531978879936104519260667340975618395241749890550646718117877122445588637482541470461693469332,232514868253288579496329302332553425581706801320424627283400605506501681783448,1904778988177029560903465493781083189924121019080407638709801961205272605988135577,11374730451209068443040179237335901094324183713,308310915688428876219196066,25962752079892577376412467714368163,1399390645775792399661878903907329772528303,1047163323590061003894286305732774513725934693338818843887395263676187943623041586280040145585,85080734133488140559410610212701119163,696978714185953157066639443543866603250371,11062411080211254139451560693650012557232644813,257528946742000473761555150,15603838317077135034059598454612568728038253790033942737390405762857934345907687301840,10385831803401509659648809564414675,151549192240910640195673475194158883540,2337507670653596743769121792725,83086567542025316080125883188442571478,10385831759876343176705040727319260,232516303910895109697800144628198091495473107009843437167537535469199358337758,127825732570982386796183291766017934838331123422711304311424166907557973944670297558786818,275660767766421565703627524,1047160837763169743533948509326917992724243279368452946384196955538087119729284348183413957383,85080734054256347578266549797810119436,10280484758770601281484328139002047311012027336204662062397731065846719704291035722616773906932494,5500252059969802936959366087728648236365499656045932828849055908930319,229721881895335532666102545,28383014287977093543780004994844079208662062588169637313685872206162699026,32026574465197689414420,90624074787994814455689503248164587532471642137369,20690533947838593192478488381596442,297428959638095574791594779,83086567542025315194610103456054944544,127827129249656318526942219903998241230583404082752383586639604136516847037833424327844642,37635645818847963882275,1047163324318673038692771745964140676389985689964197136425353782860085551741075287623055876909,15603727120481248388205967630260459493995435875421983173001851854968005683297642554179,85080734133499023252970383310095786821,2525622567353521822651808228167,2525695111019770718121760629576,228637357430657749677896155892862952265,20284291498607521620078488072299339,3297028567968916300,304682955638128525574447949,2228560480287986919146734953295,15057507119111470237786711679686574035082132550845559631190490815911805774545369113444,15603949484720470948614562398111539986734071557104154731818122280468226304113699103628,210375525024813564633555853,1241465730994234132706752162701076026008465,127827372023971439998619823113650464311649559744909319263262191523974231414814629467956137,8578361952818569532967563995663529094311945118674580710459220724292916433742559862962286140236799]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3917491624338286829821208988826635255700068192035861411047004580389812301011050281954264646705764723291051140972404256642392427172346308902412837122325995382209195816802514833316299411259011477143510478972460098968818163453733766561551480965650203049147572358333757665128355656060811885135400832301284775697711543030900435912022646078790870247694520436962147872760822028994177794032968042525704287164276285146489653700447009596610542713992580373532284111705718757245308088157309018116266376369925692854576106617697945564030817053956021994836023810730646912308392002958794235281396723277079900395384551103585527071327671105447240706637917730262035485022311023146170237065065944290890896434016686867377840884098946573247216655321029127096548750018459907440881105997250439589214363262902747914360015136562730728865274926694378983133854944960685213488730495490807805896769574431333284621504134936923550109546886357818375023872075913047451359888330053822939284117659470996423285115957830611999861635703163478944826145754467175732045288579863694808663870143670575662745632928308145861724138075306264447696960564906791506956467852371069722717890102707627694331154158939961282708823362568381739792351580223516475597479143743252032483603799031965582114191345374738970699791252085339357421668847197957597687271234609535757713255169312045845964466229828088970130829687001337615631431773145540557566912524463961165766987515351338756934891864181168652447816836570477020198961985829088238311509295657704400683735900391280381758041315391428085505608488773253956670777596647937988442444584221093787100506265258644573131537711085864415188051078717087734674970824191868093517875353912023438249337083011839087962688639179171925408350205854737282846133610810304540972841998376824711986234356278640804711441533086362378970187321369409499413120075751180576932908316074971958581201061668660235532728548585066153190138936014524693118086501255740360555561243643673914705082917361042224451969673930024381922669551403135199277369465383388505505571352799990274074631570789240963257790870482288999007889491914442604632716553352958146335556657364747071237398167651820146635213952067913873974711561228985814869383762229541891759844479588842725770563792573892192843084891737752420766330365264555824522657153908011647473969107163944214291645790496677834717377353460629669630327057280339297336359577937201191824591583461536828618209435966719593525618995861068646839068790448944263246736944307132222703603557175676565767808171433204245034091952068126676036853369047309669341246141939228194362407426530377518939549133253361610219120288358910695826939579285185832381982527422538431594029727799124982088941955223842829603551564214435852264676361252346521595433467950285380166289491243483448646537803301932742625254500907606665978161599421933785434953060389284892473400595325593124580106804170348302506692542501119126028148845062864957467850011770503857662151286344728361747187161240965206259127902993304051185939938443839232912116690904498747994430780275929902576746052001554501871210967882007360)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [763345238886848009710675065644520805650752544067527730,37193103907133142901817,15603949479291501613415919581182244919301604709436394483436837698133051136524130624714,232516966532475813457586801023953258766339130279657992367476207444439293928653,14318428809435198462885725148633286414379394255,383169562540034442997635304044225006188547660059256046,14318428809432926833010116161545804322234442992,3763492480381408787072150283505,15603949491957918386051972478449860567079669124085016066866358559786778196591229445522,1047163324318673038692329589309458123215590397704776301845495935935071905291709147318938674632,1047163324318673038692329589309458525072716072960107225585620542230123202058448741536887645648,1904751845761871141138423782990778746825614730886472515675533585871145569041458641,1499386304314752741880372209961065933890025156074549085792640392526790030690362463298240325078,3763492480381246578311063053784,299839283294049413585806809,70273941117489721614099956880630957428213602763668156820174501817898085613454049561232097846592710143]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 727222495857948892263893483121600596048047808426678936930830744331529351552636609493957073104471206471114425492842384879109146694001328336667507397707810794812057631108489722216476482903848974559141695883376533676302010734610446351943677812996079187380746339020568070526832444120361766591301710057927835566600361239439098151505085462836030357464197446297641353171820702607280346708003640613218188618927119268680383735742441504982496479174859051238157342964262635620237399262691473175776932229361505453994115759039932032552100851351852949807239578795503891858114042684032774023707362706279082662390907421399881519616562266401821168082610960797115076963557988005300864048911884940959409938786435859166662847946361579185307262971673725823447490115485437965784162547435050287562459068661947131848659425470921895348042147176249467969966946334403076546629297042387990969574699874690583788441525262826521437324595822909327209315785080262108999828303987767574611004520692929299196647567309312226479634638877255829085235931186966181956733545322138879883550337433469439728178226844616749483079340686379564729568525300435616262278772174923384324951031843434793118270226811122253723539587462300608340609115312851838104590110513025630097226436593749740426391101188793866310455753060314291395664264513312040422349211049198822094631302441217687020243110685734529178915352897571060313810096402639570136266344123505974370280328359787752124059629946391877895351121904394338958921509134066406051441438465907970819697023381848208021719849986573565614863066613250484230973629181882360776590126829470144331718679519383134490950146790508384350810988195917517939618841110825599745123243121073235878657328083229794167982646891312868709790907169584886974451372653386154968820429998661222393094814636623665358006374147021577650243579677857170447630477962674371220038155690914534997466877862570077124151784961904815277686915733617030732682467314903538786135747445680888120084682124618701284320885757282214839573946783165621864993455393059060902181348777967566136710005170007249014669585036885960194078483421390302348954447109971412309758682274670024351648236525520846934647250220116239659552312346971188972637892268475672690960851261346126698311802583636214067694761285894338351789135298195580615475171258249569446314316903602923753111972159495599937802753589929572852892020997123361251805572737007920283236602907874032122898967297516229082716919050947093938519089563538871603916296988351884030544168391840020943003388441941465712617473972095445416662807219083425005746418100351635907893477867051317797909859310411304686091135319643881146847481741797780819218271957531396973576125657756446418787447241488292297170773926492712087462566036920050951243470094408005632625501933176096176854029465960184150656237059007048071200089688886790417345635054919773001353256)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [15603727120482021586027681402043607847643588122810253195606715433580328285028181878304,1548334351154826625822717535122398840191503888108297908715453576342141223723857145804101985827,18256159462457225882046128684443184,51227133723828889129598682104929975247669136281803185961838135,11062411080211254139453978545289241812091938452,11062411084198938126797838748128456822785975961,301050571432067696150816506,28383418766171363947459326296869294283000382114216063521420435476641130239,696967412583883564673603673563082477545216,15603949484720470948614562398283194454549542038823882706693293378698573416478748354344,15603897599007769112749651615696720590206985625476081498075885268177382387286180407113,70273941133789988253493324698420711625191244889737971910517844027987869629942318733613737887035828097,127827554149177368639439246305270326382560387281236522465304134665217962789822149147142079,8578361952818569532967563995623084237395690069689198391997403481949169271262369224697226409551841,2592650813690645111506304437831978167646809239837592441418451669823183489180197137804594256059360319376194435624798562285,57122207420848225155662136270806367604872242864987341050678786376673151187044940507470365210050351067555106007039]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 323184678726381270966874606640742557569308349151981892181213333526271151796718154165090488373506129152054341294958877392813862088240787042025769739558146229241764874267441918270328375824443017404868905303483126732448843579932429091500827660916277953582597004685910996132498882747317222968312146972903294199038465853846215491221673167632540974733420212435574816833753711235634023011741031272863084012145975531716683235813361833874047587859204377524812198306916755639308250141270019682043740648638918179832915842482528775626448928588019350521607921830141496218567867060196149542259568440456958748808157757137304573035138480277730425965052371295502981714395667986145262306911599614803630149703453682544636785204191833855689365656663587607502357095920839105718142807295936009907912471489162292732618752685504480778370805750246859109982480522122613028355889820492894312576061836979473384429595662190371636420612374473804688705663743121290261265071368029020094137230976434614654873371071051366062484715809542587826453028995103951464000651436664927065737384549371480366300618240770312370712016497193162425408124237331733911634546800967186958758772979444429537793952561425273403054539276903381419873330250092648752746944586588613125597656122083790159104215548623445817532642817823189958107167852643105125576106689190749619657714055638686510739976728154133886153609972974249165747505221149206526708903500379025027230704114716528646024204663520485563250415632217422067511598471228257666425624510149180460569321278454579171229517375068319445111028047013123354238415975942762212959341243338694738057755450791091098464742973099823672865242099482102200462390082962887598092254151219404558002575541187874452759231808095458527627362603334839642755304819515466232375464594740422709224156406985841218076448535141987390400018650274602681278498153920781813206003859085049084269471075001861054307047793064900404949368176524685129352529415014436890600294287246176130560710817526516200310922955266781797298822346291342946724466886919545143778074198806635459771995430549612022503845818249016641841235750377737635193157893463104908244528108611578125456726218600437983705181544337773971909382624140864115082919048721556796467535528739582289303305996984934745676622321711725243038665940506276270949945120007759946071660812167775810544960046919244924724441037276309587343411253088046744155713443262137585805280781700085899536042000391788031422302541963675519695176293865999256452340534861395922335270124741974625423472206842535553551214650140458244191962833598937944815078025864712134028310925489233816955833357345919853370826666970993157807035145509333986522475887286079111485803768600779173886400879341047066049293584336616184972365845177128334756910061927207854909248984145600430652015173120102509718771874829897)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [207399393310001511027182603445457446832026527707434816765833200632725283269685674026149946,153191160541334767032245938397453975261076807270523915564822627151370898095319536093046856,127825732570982386796183291766018131036675759067318972535833118524053558290369041710393432,2912746414644914517725311715457856297984487270482096088616490108541449780318873693,43401645752042890350586785583726545795880094798744607266668746205047990366,308311210656097713647495263,24096770406034376672878052190070894,232516966694242075478719924616123969197856248278954382934090364694054147369210,3464772798604902825617593542098302524780320082301765566573042711046486,1904751845761965525636738484492597060630883013833642646123320422228017108959013211,28383418766169153598478853448630427514230680828011351976144272134945810785,15603727120481248388205968233156486186319404966133393846427657164250918889987035277666,17282643431280419404746526927563108,1904751845761925085719349351652812727649530614839033161938954024418329494058608997,102283651430,2228553225847193157074455538023,1904773562742426520528432302064166928224320398057845428779803391287056891152083304,85080734143402544896157597950016792937,232516303910895109697775624699544237273741369084264658236070271703392147384683,10385831793732464303987615941831020,15603897609864492684933209431225321959184265496737096770257994127042086564736451651950,232514868293735083926231141469196173755746319600417909255921712762803016608114,36749301304219057400179,232513653047103410783499077767427187355403772692316050358116753446116459981189,15416453767772203485967539201747337,209168962190062738281343370,1399390645776376709778568444574715389847948,3464761280073001577175298457314024623326785203150706131513999270783374,28383378301559955672550226633368393476952627445275540508924333938079967631,15603897599007769112749653022061769422987845503372593641204115499952612735285327735196,696981371100481597020858298937996871641501,1399390645776376709778568444574715389847985,232515310059414583209005864962130823583007915285869933654536946301395427830226,10280484758770601259238676294426662040906116394420611150537666165983401813298062128097557083269589,1254941987154614411528158727347004643665306390894356960763620845832395500281041177404495833558,103904689911951837008953094464381481971047803876231510057686162766611685518193874136439040592595593687,1047158847923848474826746311890497658578724383766250403296140574507626669707529436143301863908,11676244603097759160590352420442853430535853592810673283645709391173634446426859380805445467922234535065816777147044707180688117326457343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 57470340046077085258527614159431975850124531095960764403648329035152589829369782424956862883652661653332963895176712863354987168974367208417437802574141797973539511277069087332186085885099912766173745892327657636882278795121774364908696303792907217283295261060877198767017906907121558119108270887533092525077858587530904140736227680115464552065094485472608708784985897116843071043149619049038685752860489309379845032699597889153796470307949344306946306098312849148678390251640745182782820214853193659873898812499488488845369218776281432035363317530643114432205245980186011197784586806452743216841940124944056448193124251796820260186798152567348882726496690460684008023260463899153648878103458886538828781551392380089692893415063885476154566132017926878907760793120155148674570146005367000175666655708414609050706986489463833112683850763041234802910874969737206785915524817574879038864988616051956804121004757338374551796499612388596304431100837732081532069038679676370742810407703776940275547297017153506065775589224060278861172890332080759441067369928219271589404167369768573207277962383013126340221366442543936261974832221544545783234280376260530794806197803110422962878342180225211530162725090747433933834317362405014921367091455514481698258619340709064620829331718980742185483977006956660825526366582107240950247082723889452462008381827047133428207002736029244820413544267439794049431619219322111724295172350730896857061002280572725532240676993813711522418753526397000936350910979180696723206198056528288279821612447257855148458915466041792553165282007097559790845346173429447759644459982862511002111824148381865768497414374297429739179317293547323174806337747167125369452011915391773387323879051361819867709606706446533314542082535430216974926745379560865159184114855650667685793115943499088284246166553128987791150286306597018960493895544113184897653058005074324996575518899415778952407654059900708278302411014398917762808227762993806389004345406398614114251877441430928176248257744869661655589163266708647017537883045163039109336297757306398272155994755184682409217437084885462695061426044884764182260192470705114419975367465231736471814855308670058524108534336692456653881282590538522862279981978784889972952261115719815316730272540177758418104203112748394491110580259468240903057249006266131325448703087889423474475692435983427176220394024773105039597302757614670600846464254191412428881720997057177800004396196821090817889063977915016761728457802642418698199290486463785088064675695780909889902717225427068953389714953581024689848343172394223816626340297886331950199286071992577337281501347928667858775302474837090357951986017418812233378121402954937454966684897070207410222319325031080297200703245797101075791945305845410210758539843760770020919010599217660700741825236421366005331711564375349115741756232885400248799058739140814182470971337281880579868746003796100)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [127825732570985102329950099914434248822778658551399718485512255986022627680232948609493578,20122260003954167528436735651097404,30506011848044368562140501685611326,213359592980738595506345370664888609645,28383337861639954971134411087555309292130182467772055845531483503307172726,3464748115232804167404858201252645475409462082792298201501528780352437,15603727120481248482585533850516735975307153125886896473766060918117746414162205780928,127827371942421238012248492141660531466963375522853380936813226698365225953357475599002561,28383405305941874710998457728246793237404507765981406106567886968430963674,127825732704383017327340978677166714121934575578094891732318541071645414048393967937956827,15603942060452514907263421980472039211809019179551561374898240510571797487442872675295,575683851827576499386740258645940234454932662560169787245093417384880663772643740205339932661258833013759]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 11899670837419224437359299511685946275928885936309855130573076066703292177452334798525452827726260606505487461271234122108738331483071489174417144890895454548165914026852984261722212276449490114179209569116476131325620970637440807946749332764291243749989909646792634618226979174278754291500649454672286348152173574427054719264929281761465126577360952278036584511032754691767251547460414317528561964872798092228344484944818640694922543246868299316590044024432806438808274713058989481935716273206324558968761364696153089334197180167975286876137769906242468255122240572888139282890226270928517794441116235242277206746430879025127148965428951374984157125631920120491691023408288211361181760257179433632143857298364935125945350112731377318672889891036568894893448225575937558817234398457319097192111134639764896590810561431301184387922100405217570564706143780991260806985357037779020258132971967395592431386541985799467635935071460930874769075569916191188279409138344391852114308775291320897940594933884161159992716161756683394826701613519008642148841649740523337159671615935735141256883887202059057455361553151410505366232990982680800352974015336938102417540594995528302987496283674701392194577776607699206290890809544490542602145708180860086332800812147451954786923072297712577372719619276399780741679040926802687409030848560452708534131698670412610139979478554004867945737890457810013858978045233686647269329170187066365601502593329607294271884784599524950670977310896963694807576996260331772819258599673747178803938623693970052527501744824841393753055794105320268334711689978589693785575906749900216529363168029011791012762388253433288761283127548376624374825745205138097687996930321581125965864045184552669956456627106156216774875931268293479400961903381913876169336925442904553476310311763030399244318669115736257257185168352982693264720687739602952479588438959795473559227089117709075617070380223342174830863306868128338754168291799418066535778592097325438167018355460612871995583656814129332091406300357047706379328924563158310218063345769810973140648457287571877005267272410492514524004821054582422990550005543155020339870783297965492015770673522986133987568795475350943794652912682844774283356848664440955477959318492536051636634638758964924834556930395403822866644137275081385672454027390108305448025716590208365417387682119718646173284751090020445430620781207978516460758096074367534322354872518953455859202344731267193653930006716151492737398497116202222029318194662274445487691039208187860274793593682787251554019971193603015750832782395685095713765307756635527358648635079489704691622522055008874114423699436520973408010662827336441310344934723472828269245193659585363123794708855005428978234570468678084826822875349831376372164491594430769233643698370266054219589193759651743888540156954518834826573611064265240)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [33751197367694818819208212208200843,422942885160254414966413354645097918956989477033269910955491241362,232516304045719527008376368054659399898303713393608162019791464167405920365971,31436548934595548851605,27451998048306876820889,3464723423825255197044011757783028952758771808769378628984283037871514,37487135018548069379484,37191878787283049950621,4107678717906169247,307094609675629017053277601,307091953200501355758267810,252573928226992393678359785033706679715,422944090093969616967062898410401714620365064547912229318994865573,301050128710209930880232870,3723878399124258614872790281646,64283750380051260350114537017409913205917014399699338772000182,272039745962226158515563961,15603727120481248388205966826791434365498269164727346811491221316331565437557395303866,140912772393601933086602355748039994812,257528799204034895367744960,302259054529800367040474565,297423793973223808626896326,20122586822542685313593388487683528,1350403944268200818984227919321463621692879,15603793846581162552122607186371452463212635479387195977944695064000253070774230756817,1350403942564537838235371818387781276347858,162183666145628870042725544627421130196,307104349052096777432182229,1532004245364074871640903403622249830987876614762577936391478787364414111725652452716713291222,51628672048512486921801397305064146956719246801674509673737701,15603727120481248388205968233156513132391716812286891383398516101243692113552398822886,2109697680940103650995024866791,696967412583883564672570601847360093466088,168829156453515643348520820358786231786,51629088887304352725360058285998416726341730258168967162932716,51629088935202145885605739624287779748952473661352844393885165,51629088899284281646561469506514021300117102170288646217706990,51629088917243213766083604565400900524534787915820745305796079,422945496164836168545741895438193285143183574528538805474390093296,422945496802375270018330816190962029225224428830530734571131940337,33207976850400554954226,422939871734483866290590525586251862301885311791405325870085090803,36749967916137334844916,37340155633507915410933,33208012896797813878262,27451998048305802030583,34831578539479455084024,264782354121709476276448761,272037974948632716422622714,1881876820043494744365055520251,259946208121448173377924604,28383162628575266051798010538641775583704443510631940970919634696309485053,232515420514335831209342642139625688700323890970104084904367477070922943213054,232515751690300942223451668734879367398249916146354717647961834364194698210815]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1278159281445733180267701757571471497489330248844360289715426195168418371576516076747919332817371159472401470313325259963806243265704166836724947512527561361159869499302981067538479379186903692264240674398953182893454052763620669892021364155270765904433695181742036212040238652506433203145044173116564468651517231581155319108473589245125044445680922661865930890898472064628203142145212697374310782731925189610870313276751953942587425659767640603184508727838103507057040880403254716182196709009281207210275159520274582832661073681345001099252999739966903315199880171578074944378967234409806366293144430675091063807091171803598236039734211818366409731872160208141099209220706901213921188395988774357256620528578920355511464467891388199813951019347601674419774753171577819626161426283949772509584886098490792965405692304050812830920553324173121107841525444855982630943392975338120352871241143965630483461545829422006797994456037937951644990696344610202143374463591814370543305800295065618034936556003250333484474458753891139684705391986457453717121266338747652019009098864747892707556727863690392596754301087244040972648744101448085281949788453843739070633708266266851081616035951634487657114578053019726979453908619545841267405736281899350093248962664309543836068710668365100409938566593101449081848943006400997523826798818127295617700513748187887128530628063590305649882388238122792438435320699381446260626029624655407766982937873500646213781625165509113388831689463910519060703864955886884796189091239412745102991127447868659619313981172196973757949608294326373117700386787604132647873116967450884114709008972224962686045210888996933018816489950881987667516365087532392180018658920106707818068124208208227007233789982061027683114325395401241337180747790670373816209682686176921910576425033496916188032957167369252148367785209124429303107300519948735212662178498885039053266973680139305265266063950309329542197129434204537525311105843357210579814831148463424064971664024599677219304881069904882864582094632848561581595294699193744846349414728593631200417226219498858426302722399179940031577142034934571771417704519965475568182434977202529815612744905903417544075275079869086125445851499823655249674649068167699972241551808045908253560579332254634737473889025996448304404948210939770225040241950157109069926241426177634209723693950732651526648817056537259218759980836664780059746853444591833917286012924063256605989966554491143499572277263758039235349323852551233577632025108664575059621582622579506690393569135605653968609608021589624149807524322834265396492112834158140600887365808186264408193150627282548062224684152995722485286339765223315260616615302286359094130540233793342126643572638812498457443730334057029911058943983166896181435806920483796596449217682689394258603287633169002378696571740953155425211129059848058596077610205627480457651555616319283008291423745587839127520264969527783421239622917115479117328272777940635987557815831680787626550062588889790208307461680981497759054133569856762602650600496)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28383418766171966549225925245724177176210156943997064982188848979200880128,3723877190198438989235613904385,1881891329073755308344841186819,28383337874811424523502775942322084413587305615916531168378312566906990085,10385831803404314033122381105376774,1904751845761871141138423488718702883110388459310202100355987071761999323652730375,85080734143377149040987331453011144200,71786750255154611560057517348058443273,127827007803206873401840810185539500434582672185995042447850671106588734037579135087193610,1904751845761871141138423856586485130165942989029955303516582824267830076508122635,170824053439427783161850441139592539660,33797804233626825141774,3464762924773967288593255406394152874408518303242582854344787396308496,37635591797640520969745,28383391781538512017232241532755074829746336333696557159329421624653819411,80427868072389214134670140700502044183,85080409446527484403136395643775135256,3464762922563471062816227372173555049655813345756858746986689798778393,15603727120481248388205968233156510136312958870522335514628061389934594148383578074650,295005499630151183516184091,232513653262797796675219384402226278456603033045865749196159439633935311482401,308311063262366074879847971,2545513032424336043826134101559,1611746115324234760197582178687228717084223,14273859984150546404214073169727149656487243333,1383072378043170102257801987167941849394761,307089591692840209402736202,37192960029470453771854,2786653352262989308954223354945143995647002020690893354159046552936790429858180690,1904778086202047837239487913752262174287850183795612202447981498706313963887308432,307093722664656409550532241,2466273990020326973540907396754,3179155757435102593695609007784,4468072241212075723,28383176108548599749717551141465056483149568588085339474410451872571633375,1904772657122729582243965555888796170768543114264354410403458592923979075441045234,12716844986540986507289318918552592127550865996890161938803842882061747078089427868006202731310883,29856974733472189105285962174607185,107012996063950136188990948721902792598,1047163324561565929437855712874809447419109049870447143750007093371082596790240796142532997088,3464723423825255212010884739498794004929551549788092140827465615323117,301058835699517911549030382,286550102550648480237826036,28383176101965174812098915861794175537287187909559931073708930627485478902,308312391463996776758849527,1904778990827798977974480868751210772215247324900124886984303312465987662798303229,85080734083975371001907028593015402494,10385831787681784655843894825725951]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1153456620746768057771083300854872269105787764877706602113641961968637568104546230762218295119371791788571361865295664538869748392507073793237923165588681650369390429906706837575986183547771649666708508008404628471262320745930802460462939675538049120900745825073606664076669963339660443127846713278734430090853832329662766081618607272891703845010686568020858060658923789630751541807034255976934175980716814007777324205208724762071225447290066031163385895755284268813457230096767178979115740471162784246853497114834251161427471827435802009400090271985255169077126221395932587717130285209313222642423434663393952803004609818750519429991927774465434573937244123773918045071428324603496995841264250832774200348877833151356266791659525869593531695269896220159715974548918089387085518568864838529501066992053218872715332231041875320253142538543263569593238392775402936700109138430766102648140513760585743044871428177345904742348579085429082487517720176452756867995145741696163565666135565413599861694979625346892034223611450246736486076073533010674453305827930660186809837238922096047264737933303230188636848535762443028650022481722561172278174784517097402898194935617458336014659553197322877104708269617201139376524327605935534967697432546418294550958105123309839372438251047128437886826060704598352519767999223927207332354127103457544557846642614144462000021385776847345552693466760989244882866462713756396709930877386069010416202048272387958375710637863382609840597984401760422893629087201176250970420943271329165345369928972174912833526871335583850641564956249178429951042518586478930149202523949802305912999416214810865444125031720292827725968512007468418115080837519903556378095992163326536661138785370272193234858113023176479003519349263144787708464062719564834266159191011376513005919463862323603020026194412190285419095596851713740868214362608045590626159020235311632605785866235038965365403293927468259831359219940753150391643176940634143273649628126107226527869765349881041830057489562568371571602681853116678637050402714370254149893520580753393310633593536686840556155003311001808158312473191439039033272312081582556438275251018516758076820170251955809680411693475167354378127736743206695414408474566460499008611478535759867475709402717206103052676995417866991834647922813231942736978455323679010356543181074720447235764304660823177223910894328612479654049817986671016696085316566239381234550527657699349515208172177934152941283608421469607458861549833462047338063200421954218037955549876977315431929858636930717570976279254592038906073700145395323335138579677853766145820152075548921400563277639848620930519701730672420716124921129415978755534370912141117222482087562324288852283877988182454161143771492709686356010443309414063696893840610718379865210769992987379608886986516635086140849953035934946845235053709982761677877467247435386548933868936374562272905651637997852894283166444323287566935149240521832971606409666085173258474960700054522416800619372314864131753791124854119794506530)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2047307551473773553679824903062659054448652,20447046011898444968406301624447084,422939871072418849122422426327513166748431321975076863854181789942,232514647343474068524280297554941609265012425180163202431197234184746966102285,15603942074026870242293805954101865910855071781383634679043598934812252685831412560176,5709671415985387303434368606771769558005461374,11374730441236288354564437936439563142407434706,286548627387671304760996307,3464748113022872073613265247119624110026072792855799801909628397072852,422939871072418851680273348111235773582802374259688353455418552821,28383405299359856481722616679663794687500763141239877016604565243538878972,28383405287841324580474174384579010409599309606360725957169506200098615805,87772013669419279559467494175240437708763321542897484860153605816661448252382803939653746068166717951]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 38080604356754487811441561841422678737072167170613635923579118018599747782460339704687079012096552714395742254653752319116801879203555214180533394166069006892372918913655512806644508998761220333627960681777459616156036853263144674820806251744713735900133524151084544028328335130132101962476802628464893510058396195946747232102073030302409009353330304026070356995374882349640732362008714049153227273585233654621200540508783767906241688546352159762782299539089002824034859985234032261329857119722909570207546673667952002892893120220672846299420071363650702590174954039880301165834097444146345890805557929257837499245498027377997715970468499408420255274520653525888335106586052566547958070610912183462577271214664051837054627894493024332064900473622795692674504456697753771006567730522785043324429328360547351878333556238094427133344720406414311912645190854401476836364093244544186472187106696249099287275487475916597779236630407237155437682524061247720792633306085348853103442300879219669543617651108936295431248942594592614380288642999354801336798974183143789575880291481640961136595220525978143012264980359433863299077166313817997521209448680492827629515440874229726438504950211644987449547676205189008581821547106606352881582700678284307776348673637885478424786413127741983174193670595436425450750582750957998940338701493365211310189611638894271111807513974541701523312505463082652725274730038627719648474873810717487845563390017461747347401290255126444459445866972957910178124337634524664412009990053918039852868233829004304941660784711374806609429460062904937994767039651086277329441540295615189784935532427812546808526394141555303461886382599281043905309619117771106600404427869004497012519223518236895214438455748092928980035495470431166087430438661927491508326934616425239958111937611827471036362811769003655459586590499423169839538285971632543782089913114777357124830247095681537947268168737349379088133444632627607587952985297179450453319157972791707959748595985160343421156711516757191856329294139344521307183681770904584464572609748447329218599086672462898842494869009007561532999526075681459634993553316232411747460260689692053161355566302195483545214606107106266203763830994814473866783825450766319059531735688627695416714672892789143686148631823104540829041243869510362717141756208535002713239738168086692236621591589823784055953416621049539311995798719902904446386043411028950505677073450664294977559784576234618351337328807804178546753026688236585407214268087880053208092361970993184278437255745843293671121577547333466475696053827045143068294159020527663919921295848157150368144696776246673637619728813451731026522391716909727876895823432271909685263907072878358482205648956547329542456883091637520621338344271380042810129993022649584478526316800952216611829928754187852819868087584637794223478207894579166178964786128402725)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [257527913382008192785134172,51628402230519879043264456338807759612845620358279149690729108,6899533748551665516012453730139662935166175817532717448888177706067516853700586966096449968987684516283953832,696978713942792017952130642326770531480473,28383378321313443478825114881399979034713089622474030491072470317083309016,422939871072427832242459337176942405942573256125415523625122837472,1904776276840441296502080875434399372600186651226118713822511247089727373216494562,696978714510857997583872163037142301586405,1904776276950653504173934248801151771280964587179204908940917782742960381096801267,4715997637963299062873059058670969559335149786040821529085052716892215218898117773801225883614993957612598271]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 30428238753479598550965503878219450641589762244732796782913002191711334370631090605152532758338274784024729165192564247323648660820082188848712480277295632177516802424045096679699320085758591437322587307578755211589990792152401557368031032190528048267154722825501759003445306362136517216398602515246507312224259181609824483761224762133089125853140547643620760833726134989919108682092462964010954129577785733286740518628520115101107529683662924647015841403882600556784844153796215776049452551053046893055683529216051598773637863721554887395089684941002619567327297754128270932389725307104393137389165490810712161104156896724681014458484689430350798777399344051970676631840718585640761827682346784268829165579245913795626029807471608405806131672343611855374722032067406058903536745658337980821754909811873341896195297644965947579238241107932957966441569238048704528671623750264768728860841787394434300791736552001147677720384502885412982168510697261813532430721709654249642987619138310683255234703896361771548940382854017179617685111988607106384365844262786537794642329585690776911126691796806639973675409220725870345326424346632848873467400064369639735597620117185081424418094555042518083618208077932835767772286855372928946965795658298894382073731243062333631152667720121707107588853566712646399057660124553137267719576724667918915664437637094251346818729045968739401735603568273909413948834164280348753471991153051967649115747263328779633285012065531130182112775217613869461514777087671159147949497704019491770851782502375046134054603605378081925756197256060343432041986586761259413860380361362494816908308756812411275358126777779885468539343214435568228837536271066277472419780139663967347152479756649590706975666030476782467087302301388866106314231614488801525272873074133896860227038534589156547850887555839424113952041357583022083328539681772547845642908449320517970830358681072417862263526844234699225294826871764034383203019898064682199472471393047024076799641685705418682411351083577916025328383122871475676158333170987327912483435982500774056533655047032183899979332083909743761262171181890750314330782640719578750347296208439143122162553859589390866257481549975586048993330782485306454257242524778850158172121808387157406977551948456226236802819871509597302006137738468401638113652974155024411957852300597875250089504545287122203687302449190062157820223697243191510541559211343133359044812822628036198985254866579616502378548488496017675555683204051555880296401637843870012873990819713952649187026461655207260659420560650467578245777998206445667163532795305108034916083166193736580226091667645480141649333852394559531032088786064319225122174797894151222138098664380657775901893841080666017976257975718273624784833471340944356703469110479493638434662547212887349226008818292232247649010693652398736791618766492571140329)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [85080409486188720408187519901994628155,696982703249649508479343382827343434724431,80427868191265308566957683848541910132,6302295194155258672273493205420854579171522747343530013964,3723878398533872721526152508686,210378477620868030871778576,37486108090093774353681,166168672528053819742415013560416154898,232516303910895109898937185228471091686579879182083638370793332515953626232091,1881894954818214494106166965532,2228543553112470649139099874590,3464730012472324638697576703700868487874316310877446692704650439603488,28383391781533289345976782462084583378998087739558770545853926795281085729,3464769504581700359616306452891179841478420751781505755737222433125666,232514426541522385101629107484334896327748726849126180364141361194160750507300,232514426541522385101629107484334896371319493026722011743084037679498809750822,3819448341754459432,265995560126475720693298473,304675872952972190298813739,3723878398533872699523302995244,302259497341767516307961133,11374741344233143026665970424520516869722551600,28383014287976490868444642445868324730737005566755749987017094072990872935,696978714916119897961953488402296211289448,3464723423825255232964433892317910731704234330162256845711396867847534,422941679686990040583182308194405427014796289308903055962433041775,297423793991242609478186352,51628402230519879132467437132930133278715987436831644861773169,422939871072418849853351699955212733419512393554649491774473418098,207956492793932798521292170,1047148401221487712634333526147220529526034534235004726498450410636729593709926138692688360883,422945897899269407965658308926497343200169870124587668009076569540,3464772800814172854402250490060872996215837099613958453274479086712265,232516966330203802816740393977961657938441019286546876800162126597699612358124,2545513031538676159904008877550,18499736590530773621099648954545648,90623271569110534520873713737164222799187184367093,3464723423825255235957954621013599742599596086537538947756745219290617,742379994241556588154751855611034896120679554704389631]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1163975950332374697365673067401727225129446697817948747759250622979773519399031910689967814126173066700867614832763912683898269749309281281815050193020645179716702026296973761304819978726551063882194909200589893605217504439621830897029523279582591203509919922965282829788087512028568331581244330031863932490506745568534163553741103402828633003284137922522528132027094409357015113636379215189168044463812967018426634215398111404291686930332942216390007651425755770474011563232930046269927068320316090362616755645744586714793691674579121499109318196822840338703072256383740768858161669549274566322859741954144618662751409857469880234701007504623159847449891101842268287340642161614582065583301248764238577148191027930763032990184180524428852247487108838563540699198235097686317362041072172204388237647486423718241500445795986229330713994853671422580428373496112042558656606826320436183688011228928430645466837089444858435842337530824765996135493775700940034169663322899139349730917070472174754664695402509149995085970680650249643631141667597781123866518598850747773641006091547515254907390281711755465125708271238133434205446772476147582289302116258784966994213389641723518658030376108064924905704597838466386015465577217659093908071128611610440507054026136807339351438815391450979477036278702495811283570511032478882186735867026423458039235658831640605504228232425973984342714995780539704642541135589092080511737295197649465696237919904044950429339850539877943014659530549803635059243126259531870416944014360078959836452724721378586936427035751478114132597315687349156647376336102523653891185454326200875963131112341788614605897160557551013349885697767428952092975915366923979164176624117839981659482087337122865753411359895327570431362146275741622855114270302831361505021428935362250934656893168413986240884014458593168058294339225697033752940282320410846103200859143253308484986107021931225658978000000090410743088348455028506893502254299948079719615219764864923072241037078733318485288312385489855997954799876209100188714847734357755431981121450074316926511010414905730698220086515758096225879751929377609769733567617166828053798877260018410366975544361785698742323086844327319340497746457082866616876014614139609739034708037489084944838261011686642604432767468383175314387399053847304264484075557520952082521395570649963431033096770242820918717567611121223612903195716775030295350574681768141533586541275718603977427760773211821024197979524499171961724987977335894199419184922031174018952996648188803940108184553177036188724268318477867071254562074704480824765498436012593078622835347527312445399262758825765351534483535478992895595004319440492862197830613679137827318214683932735858613810875686150014779811468390491204576412825226935672577465912126428112814151924950840157378983863316076361545613365404653373787118973105195569130694122650946578148551487483315125750385682321775586877029666005910563060465711642089446874745389976726283814793176634999854252150527644444132349)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [23319422840687685449311,51629137927156910152057899038554432766971394146705731847370508,28383418756296126892117654508573287657602227521974975086104846354351044365,696967412583883564673603673563081403021070,3723878398533656460770491021071,197400175179536548943342957997673559824,167502849718975651041052301888836253459,32026880723170248701716,31140950614475461441301,34535710009978527069974,696978713942564241822819398456502809278233,85080409416810878831189195903544276762,3723877190198438969444404999964,279289906697023172663293727,422945496385536489114191005376488470179141079205174784401112741665,25962682755250377323052882255722278,9817805424551365840108185407240029,3464723423825255217998657126033123983714820546059656207903585192392625,6302385000873646258790148159722393897784373055812042405811,51628990807584987026727494643397832659915957392039411801044961,10304702155317857622291826936690658,8578268239713605865713303347519689060435891023758521172178739612463538162732908638160819399210990,103902987666895872835035756248333212886498929799689172545797760490750733512720363057493870538525915120,210378477620762464870610929,2297877871589706013920465172466,1047160338982605552436081897653092685640039602800267348134755393251359571519390085849417562111]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2713491036180338820486042005244924483356888426007454178123152839006286762879342127965890122365970765640805842189373016119976852925595326750636192974312129956699393540721003363365218964777382146474576360075891105271359344438191242456560166035289068271291854466238645780339799757288790489423638212967793135566263881278072581607308595014916615131941805750886911074431165288106530043402380128350926299413069727669511766029315481336491039774879958619712971701964627815598404562190673646118157977156264222385333947984472758823014780831590901674512106177596684325472295753841209463060045245382162642553305972017519056628960529928492863590484841812352161441538276043064889645978187934766309675990580478447603110392069353094177237008761474170445288104085568848128432125584392288446339940259582143334774497164814445669359310848358334769858826078109169061924989546192615616983830242420596684148652070277745836918162975912342058922675890095791834553242958591312341365198246853646048102660001327450669243338704625833937749873686606582476502931848552094296977186366380184027777359727109533884852035339173822034073598671231727085511551566358800698948965616265144084525353989484948563604184312279827058686590937894446534956999212700247602160800377715745142921671411884079562369165901005030898351912740273984354022678245740553654758582826983781296467102081361139076118954189520342011002786984604641319904659282062232320933488268946614394309926523340008239443671754719418083791026161132712971266779215453042110847658162223442773627545019669038422024264634799921911822600026515290617767840775358704534907182595544179779727233316614705887362083299029498698554238487410427623138916870503501774380845388359127296756808757361407132890118107488031867611601160176048624485579371944321219418081050069071963088597821773444984221808607309625525494371018680967812618652002423834236080447560904519496975759352459743060878197978464359498472230671534191566591793970309326098415456073510400141840385579456927770807754775869381033613303772375974537413435017904338985034017785683633706735769142754805762579728627222351996174542363368412077165461502214995872184954235204509492188620030954988078285735774058653127982820891509089768871438710568615297583869601008933305902906291020032396855628111899976361452400417017109998765484045303835461612763030871443090328887228864625145901967846793546623570556316423279149613457432067800550302114363316061336767440783226620048857051572373588551992602907573378747261566791703690514036991545328533560151821047790300156669548554856835006349925744551851594074212351663085646721845529211836982934520739463834199530364803935197598766699617199154018975794515847574281194515810466367063130676716037294647751985913643173859288141077941434078148446904270642602023067278910809833843976123449120521271236518765515166065815111436758469625479861818447071729975268964909248718356647868476663823991595180)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6302367041941526736655089272843169480098627523712954316996,51628402230519879132489221185939054372499071478839049288857797,84415795567535306352132763886609217735,20528136015678725473127525973407946,149555026223917287598757896100283693274,28383270481526574008932578511501264672875732155303247649058722195448969477,6302295194155258666828975090871037487574544302256857987581,28383014287976490868444642445734503909376778545910426417420763136571390463]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 21959897239292627199748753306583742880600926635717527951071947750673854392600120686163693422209305749971209861805738826387888454421800254174443027458374846262659060268583868873481906962435171820641482172454363284047024188647064645626678291379859566578697946814060933702924876349354693648385863234589598178612367878043950209571922429936936192516179847688825075843456346472129535284056102510675674846023110943205047526033544355807179337137688286603297631857699625474884164126821324380004157852512883827906158627557719321666802774789930015236195762781868473066088087461334079594784184710750602323220609364472878383307712623190845683618884473468886441423993128783981861610774084579040206709946145198555168698726285083608261947461703467948156654442016528342917321060240070174285805697144120738203663511630742187123968570911702406329738689347772641536696990461727141528739194202565406904124246498031193834868015523607996496861818778647827631424602735469339866608779893511434676522688026757241946085851633309029801267544159818005604236243494435348937164920439810154170041436526065140721191926508101254860448076334872882780572834395806397456662829987020029901468819000442487618826964340302911239895555970811659393623525966522764330471532371216681479074880509317175496515265654673301423234035476686947807678795241688101910684102997665415822057411405065521078671629924513661157763856469339839577632051908786909769138336355230776003579384293886250568440094305745189333313615529269964759529256234531726735872465874035795617063984143332974517641846824262366485263461272880140465614604893456698568309066497643736814225464865688269722442350479636086200574744963550296512441165621960453238725345315738793737982448016793755580413229293710363006419578089728179663728450980378508338681514954982504883269898483702577292784722126984761040178783695358305821400758628482162683568538011791044033741468344025523682431549481016767085568482895224643141638539063208855325615928542762959910793521830788648912104531431015362413259259439349341323829649048179171882415351655049615519098956167489457630894851610453772176852179568416877359577768654062795228700388337313051634291478484661318016203664037073368728017013694183684496286756999619110752769255513740496056942707345537432849915028481262609393361324822969783000999373042685959661602857627142038430276864537888217277521868860650061893448902637492726550381311699554865173782319692773612511534029252490768988044493992892913741885478530511086715337586483647525148979437748213027314859248244913247962529532278261818275728912536438067015237210865756962172522778966095568598780206537539181602074981314808191004082513497804540248218556026378909926944402479719270263391337464687158266730075545753033562976436443987346797203008198383886740786876998913922234098757142632)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [33832327020622881016240913838127777,14318407026049481629844376046253218470037207715,1388518230497209830032462206716756895021732,6302379016025913286933772727352301058038316765633837972153,37634745028553745447636,769323143817780596318960215081777433423419871159302871,2069121502133010475661603247346437126240986,6302379018583541152262852834208749515291812050031719922408,422945897899269409792803008090645166306275036760518684773815597829,51628696580425820558882112238447866564212861324436242395216646,51628500409011909942292817313649764075901633542818825472228103,51628402230522071920223000642585354638505641219281686256073480,51628402230519879400076383502981796460327245696411708171401993,3464739885499668586888475403261149512387575193004882330007498713381642,3464741531004225902106379483978218646823613538165526421580437835922187,3464741531004225887138044822235501301943546704264915533238952642132748,51628402230519879400076383503549931710196720978252812646267661,51628500409011909942222036586757820671428753623529744778574606,51628402230519879221708535533674068955566978223474154899684111,51628647528583833246040072333036208261317464511197221164595984,6302379014563519619794928584222954796591127811517666212626,51629088887299602711256046377953434887662113196375850913544979,51628402230522071741784365300975980489148046556746043058207508,51628696568441141043686520594263569637354213401442577063787285,51628402230522071741751696198935872505501758812739546932755222,51628402230522071741751696199666187804037933193634635873958679,51628402230521340990954810813775408615900860427798398509169432,51628402230521340990933030748044826684792361688733229897399065,51628402230519878820191660833239872170035773419419971638704923,6302379018218165742930127104657828307112741295117736786716,51628500409011909942222036587325955921298228905370849253440285,422944692793914705753672247631724600198716810466467518880697727774,673062992346603791120202587305515781931715506872177322025287826210,653316937658749318614342957114827575871922676484574363665104517923,3464743177313061492885443388426839680704601777073585555509156386880292,422942483401235406244193259804289962640379440476187123139516218150,51628500409011909942260150206263094706579936217113797713640231,3464771152497572098323353216359257668918042921347984659676958263524136,28383014287976490770352952285901327567230462842361609234062701843339721513,422940675350625567708853670525842069901596171497941499301900237610,3464769504581700368596868638863913324456470612015976898680450379070251,51629088887299602622031282195436019120194092515678530602711853,422945898144579456598528764690347792687708475009958807700004322095,3464741531808504156713624333303064306092434530573425031372377840073521,653316937658749318614342957114827575871922677812920091955356678962,422944692695736215184542525431073571924437956373143860189573593907,3464754695040684468761927058168536825729524099231748461997397321366325,51629113407228256297765373941608612482107552324794631601437500,422945697032013875591873828058975664201775491439310253508822743888,671417487789282585078047618122961433451154424594965772323951393617,645089414872143288403568111202043825371430650744828494510373649234,653316937658749318614342957114830577896344330072996393827116694355,651671433101428112572187987932273551949534169594500224433259461460,646734919429464494445723080392577436475241236249256321610989615960,28383014287976490574157588015953853218791448565198814833400033215376407385,232513653047103410783498984974494954751858828098934501193724416817541841337179,5284572486632597818602029967010706472704218610424174862529861704923996,232513653047103410783498961025232285465156029108812604738528145973359984032605,232513653047103410783498984974495088539983173228181839022768785831801460505443,12550178778022501348482280682473470615452562592568424046017122172242608413135178713481283772169062,369129250526457283365715315071557213076609905289951854186102008176883828439911,20609216092972056582804497630215017,422945295297502810844304942568450226022807044474497546778881997677,422945697032013875591873828058973473572734504238609384054564076398,51628402290386274933037136374170850498548706597841127651326846,696978714916506146134985715522683026586495,51628402203561382896863745557690623995473354212926993306925952,422939871562844364252020105909184217095996375019260575062325902215,245252951054120384636087392799660194697,11330128885036031094902094791547857543122402188,422945697032013875591293943329658646354861335987635946656036207502,422944692695736213722951614332667950975148915062439139263300680592,422941679686981053443837456047658360667544166915575889970508774289,422940876217946954250691440061029974609395011391581219853939162002,422940876217946954250691440061029974470745726991618629065237248915,422940876217946954250691440061030542605995596466900470169712114580,422945898536886334765899701681485114515875059381279180269340769180,36749337333016076434333,37634672962161467308958,276876482852898336198146975,301058836402119036642311072,3644641772358171363414600104865,28383418766169153598478853448630427514230437399482026898967015971158408098,3464772796595960452303075320683111880189935905676887417848259224189863,6302379021871919836257384400167040388903448844257568144296,232513653047103410783499005930967779998672379106857350002866238479839584369589,369129250526457283365715315071557213076613893217536098104140708571614737775560,422944692695736213722371762290398362515328713542314351086518844408,422939871072418847295277754381302967239624929100668935451333016573,1548300533174750760331050969129524856374380050245396942751203961676656921275524702539271289855]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4907852286254484105646812872186236273043877610222954052806123857246258701443901434382110337823635301642335685465248587510859756176764202189358038496033662613391313639568128495683117150556821912426234625151867681333323135974478196658998969195992599176579892966453021179386560996834263018105336837968056691090534760908941307414563622281477105975057547800071372528414014062119217227878104254164233346626066872487556135708265553581142511141854812612909004751247133383225004686489077828285305677582679024850087027735045448010405400514497155548107809975468137194669502825369677268233166706002136680056910379812365008846860233747117112424201475423351425432061292578751444728167472628155474807136595193618849373985665800130838412121438595503202329893300138879677366814847917556140570545500943829855263547629473270704404211695354825230202246036565543251049198894941641340262404538521446891685583189594747822711347408761678169526091223891866260848922437965797274677817136661943196913082159774132703831275927547307091007442589501702112330871202209440839457320093693451590737773567027290253898766395738031586507465165942822268657186916527471364715799032894749522429476750163054219814115852770529723661247564465255880045508426917925114537498746824461863618366014810922657022338112283288315913417851754183747022134372137566358080789513196104526864578123151837862221981794801309930681303013009596449866438340681980984100877996446873761913346460050110739388003795294451837663309704738828010896766575561580681737898872713291049352088875111477840191491911489278539062128790139092583017272131776122061228109794085759198746685070156737745072605392566364416559329398743447412339832706708496765249352248406921329885180525162992904623268360436777444007802564743660647639032732307193033154244009513613080917488653852142134703798126058144657844706829308590045002781519111741921389261566251820576869603080230036343311146149462322605107657264495442405145353195420980040733173607089539197135915191033379795417874914692858902045372268048108086254783795079633818496940808303816090849528277321185147388528628083135248297161085924331359571864343263563650157514701532080781791129505750059096069052314133154656711111076741870402196693880737499759352347131541018475162361027718302647471649159720015512234500963555874537508510339872346901676906526358660888881391945357418599971745250581710171779920424967519375228651298522872773593464010326851767308204077252780457370193705093050020718681286538817772909931702968148553563055027133703993088864410376420341976957834698864071850278544830099825276945209454818794825720467840192830731879784628961028985217284384728734204565909073304520503073439114865100202798645196840239544233083627935697138340067008374185456934591174393553494800654197627163925852368350353181358005316260770838022939290863847243015095224293432351987607360839925494115966419674994495901776184972029606416277589340928862353187004581085848347721174510212614645987815849177558651959861188282940666689415065626574731119936864708985070347071847007644894974022277267540610366881370428025073723000133828209298825196350830590773843689410832442620066049623460143317484683392782409055677636902127309693647714093122185179710366026509532429788697387394498289702864456648511776731085131242629559138728599676198491959972951273234235714696653075519194887867479123185676879447024197039240591538104494189832569533)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3464723423825255197040721728653309666022489315238257270585414504070158,51628402230519878820224335251623897368118277478108998761626659,19489302076985106613801990676680010517387255687350046022967355743574836650300599614558,696981371100481597020858298937996603210847,6302295194155392531189862852695033301552300445290879433839,232513653424596974814129650185077323615798365945066869509809992592005587188850,51628524928948602813805107429324948031325353023845489565416565,422945697718670655314917295321662508022706644955092869392014163064,422945697032013875591293943329657753453425068644861768053254012025,51628623008664679910735334854697874468231567087355857296342140,6302379014564099439170090380424634725266216668916821703820,51628402230519879400076377521131098746112370626118235418541201,23071475821357231741116210358284784203386009488186191069947006969327640146075687238804,6302295194155258645042927915437689702368573090790445431967,8578361953813580285847204448981956911079757053718252944042313363399193946707226314536275797785761,15603949493767169632046086167976424988461609962320166420335790665957968859526924778661,422944692892006405049094946546024527963452663303469045017509543080,304672625551501635699555497,28383135662045174086139222399546856668811609978976084042600925194674420908,32470161148235592416434,297423793991242603572083898,28383014324181006167148252217299505508930580245665690754977545755416247483,422945898120047554593045976425199340118986759379522709609595714751,422939871587364292905294475599319277890490531268118679158078225601,15416493386689754228425211498806466,3050424504739119251528302050501,6302295194155258704940600186204347340292646960645631032519,25560142365190509960425309135503495129119623951876733447779378196543336075993438403797,1532004245364074871640903403622249830987870628451202444768795001522201142180180549919230803158,187012236982919295854602466262481668821761551324604215623377814227452623707031411746290903,14318407021396939443587215975084964574723226840,422941679686990042410996035164343951533302606398622470721764244697,232516966384178003827720694474610724916419340802564463336344591810603848219883,422944692695736215184542525431072922857620078576841167279953460463,422943688359458553315620311704765209630993502199970053034431397106,422945697032013875591293943329658403005575889460378018265063931124,232516855996682959608700002393499926426011559729460285952486934536005677399285,2466273988249385499269261999350,20609156670639030518800160347929854,28383081742148224174281005348541884066137551956157378438757129890661580034,51629113407228256297765373941608612482107552414893016186010945,232513653047103410783498996950770612568887981269253206612389100013413636128068,3464771151694004897692326794420171315887984478499439604728979956612556,422945697032013875591873828058973473691634776744621425006490861021,422945697694150726661063144374639077136125511958319644045481000414,284464933451712756659862584903221263840,51628402230519878820191665484158455435757994717537724061728225,422939871587364292905874327645576225878532943865926358554838482402,51628402230519878820191665483265554041803350759757529217777123,23319278725499609595364,15603867963470372093795510689866615340656246253279995426694108880290973156131596058091,105019153991030086409693418647981080046,127827189817212591850148093441905899434696679051641036874230537210481779409388319754075647]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3554834876060467173228129567875912144025794407647151592070912488752664042268836830355819890042770259590292998110214589232984946767363741809397331859603584516629917931503557910602227090519730843643368673690414388772115435760369324969673038076839530996769431913344445731095146905563503244534102276715591765001329177638488229590427127027633947280397908877467702279540484593677884158798876440671981668236712428052923741536828411927038054107039815205833002245093790689358524016497203588904531580473137107795404034705660141943434587042205621414763055017267207798904042486190204739158235314320917411474640411993258437796243745664101808446957235309739654396247876441878790795345544676817492981730844501753535387952870909293727253787221144831467892847973758331631545530218499073087852671689111909117657606157699173041672331845271290006551189654043072131384208650674918737754597205591599235966827197896126220432261716808580858264012009434555984561648663520771132125774357214977873153419541808741485769960566904021069546340297333241700960259589722128614372981905395313832426287801554201566128197264304636896407829750269132801964502403176122188866386323060496115245242780872180650308429946739371929826441056242835785245761849479940929043905643691002005673089835101227530601899757052429813755197456556320798413705514265814791739404937992351703105718026080010328810352777518964950374617294117714696690411792809463509436355829647115667439261982846072019352692767319574390915303437168674050160362332460050801801540233677372273348401060096460818439634350371556798969110529827732729641938949306459955756492220246488264450367538704036768114900521312544919894389869235390580153650455525924989301216576224453080333313200708519251697357168861510582952957426339688166108737103243644152650757273875007658402754920106110368194029986378326235046906774576621765925145090078027830703663186053152494695251546681219272768466175276793300333886502784715446647756471117267770890333403719671234409760890110600817034900570244819277824130021999166447240492106490217003002301621572593499798226796486716102458629266290389203160117254541666744979478278853314290485835662497939598524399345187419354721558388959188380507149239459027017664699652505247675968758096237960463064044566899004891699568141867652887303433347456283965986751805067941667695486134808876163034239275839803091492310447218350904417561055467135684172836817330665503556015057683546735532854781288393150352901764737893633367880698171795596692833899199429043582588012660350758349432213315098951444678565729510362180153503893365186120686627670797036294370015557386476632565744520226323801708633267385599420148904719480171864578413727370610731990625715282266138360377082557093340472315590401883556442456888750495827802467040631517473649286007924258019944974856572211189911112722207706492215075731057727508964936984892595586931529209718949852696252618786197915086655408753639576056681774837124179480094876584362902248226011006442229565271637215797718145172722539702273692118666971696086102059719492856175981353946184173092)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [422941679686990040583182308191745997457661961968632050174617632473,51628402230519878820202557178437046674835175194285450478927578,2525699944805182400079638380251,422942684243974003119476712720941425076743428677243767979103928028,51628745608298448484455709470629017248046085967280869945032414,15603882787571229405120019488273356725756374083277350217835946714303312744738647359199,3464772798403765752094439380673273722128062317895992436728424777563872,37192905966481296637665,3464772795590815005022642286923611742408517802857909214895416735088354,1904778990938172945322319825351044381820979331459045711501095453284711038102453988,308308849310788272138174181,28383014287976490574157592401127912807982498723170224938089862325357821675,422939871562844364251440232087510996686700489243962886096826580718,51629064367370948589321907806165628609567749879823452160835320,232513653370672140747502610238596260716233982538958283864214867454415042690810,2379065194944471022192625815024413884992932443827978203597102589857087424893468412,28383297421721561379399362684662525770028622131559938965987973724879372029,6302382007718293005098312248731520078382269570897782161337,15603949471146226149434632366066734325473611220314256357501302889770666973310342840259,15603949493767832321069440116575675106332496623103909674074545667162839167179191926728,232513653047103410783499005930967423170391722738468918473117251451601401331668,93181702598866749639148123367564626951531888787413,212690597546616853208713669423515320278,304674987257184816554033112,422945897899269409427249149235534954329382998059407233124024631257,1904751848633402060102045093747191703400187361622582374376358534078754330025836509,1904751848081235392412132840112616567402938305795820019458305069093271288511643614,4716004357744638711769948706904836590141961585887922756705197971769030311484775070136437685234043291071070204,11374632430609613465975512980277225711599173631]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2317014788236957649402381302774270802915382844233610170317882996117089319499741841139263485965570517579479175863984795870944685304260458816506900486520783927964348053632680863619549398042806101185433784118379479801127899134397220267799263517962019962575855766217505021280248901081608230430122042436296921286855504120877900986091657748495481172865673836400805355469076290824727251169587891021650011235875603841572725509825746977106566098964324449664619072673277087431837327596864582329512162303005110274700262484353322730598319092229851643054470412027213282779396875538432839285367387182220025790786409026143623033498799016637038920513460803211265121493343207636968495928961269581391442513886700227630485598545793814672756050496593959088718858181750640306260600894663952600374173813268556486220621175843661281948664698345373998952904151438104360338276523419105891597111915431038060746717646906917073723123010529862461788778892285781646030083391270012342098670024210546713559500017002511916126293785572238017532608053220998819306325107607820972666407593134980828971729266933109764116374231496596685655639213883115905592744112425676929830385459072494873889568305179883353273409960563991798619211643458442865305291696180714810215365675632559895355442910677758415077939008904821575509768099340295293936762615640158339789759828565757002854609925745733350211140634271265788832750822608697288821772466089204342927014114267817632337400399246941965576833709866520957979743418322130833944424149542715265348583286606591409454400554143735454614518965265362387431552366076152885199836131250432032496738391621443088812942087773692097759718181558572899325084093580454839362074839865722160118115891708835177970010461204766002957017002772533463548713541116016335063014756465717552299129233386423657059406337934795464220627304822783908922944839836473828039661985100602246090363150434408511175008771165477291345386675738892465429713104461270292884024532009347871173690741406595967316135148634787859773241540482436631308601686124155451453452436347115960719824568067901836767342914188690109615205090551313624319313332702973993923537535510083205980922138221292834175367989912540114302980331714247165222808577527965565887434479566585809717019545922671440639258850636280757420953993316556387920905474735328533535370557875916555361048285739994197021631906150547814153968342029572942340016607900991288940022035455417826683484080531486652499736063359915781335785581540473937283290913314391178744979330087814975289187569196253003126168137624075833704721904140148872141871199141192464276852457454253809331469329345313078828940352771610260290187577402272948951221771125292494696631069352059460174284080285026380088506616518434210925687343326101144487468117501951324157974255013029427264970265478729050660678695719487316318713841007323013411151258629661159865247508124742382907933006235609992214806129323735967434205948768972970749617529786080955652659859134411428)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [127827554067653405436488478997237342835304933429905568790156087695287643738016955579154483,17850659869129711178021373298786372,51629137927163852686281306825103510049725700976261295504277636,1742357385470786584787603307797322553802890,422945897899329274361369724654912490158863007334895758576121201026,15603927259875128078640614810921515160301865902673647304416284255744207300483890463113,11240925972037972865498236998309180535580344739,422945897899329274361458943969260224856475396449967508747019272663,3464772795591305415568340739689876976376140741436775047781012730724841,15603882787571229405120019488273356725756374083277350461284283080009056085300820754923,3464772795591305415568340739689876976376210124107709644593372479799800,232516966330236714715839261405507356184362962668165300348441583113204587741695]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 35988288188105584966674070766006713553557296329273270200070125998119928020363372237703112775899745004953200104304511559057460913617572529881435254567567017339010676106020009163476298393184277889149463370322817508706373147761473432330059947518567685755059822139609420397724162529853022501070159218415417894609984267526685481623130826027093374826626239056084675415532589787477805148462453884023766640207094898365682719287072667682998662175946636887129856678085725925727514777144671518724607395269882267979507954623679058820544591756354257072691174493121420152227408278788156677534133667485016227317653033725216846180415302449811386501180988239264058186244257036558336505469069490298194080529980203121000652517336245464062592073206168583675953407294633953245537057150699364670933466922026209673324987679492640722504182540169491252379716667031106159671437872059734921935961792679098391395908518463977546907673517616584566013631524431138027491066780666773371098546169629181868640949353923775639287588653767967192633644334735426083573453400770677231429403648475130366725143415312903846393165947212977517004923535121876862483194214820951474213444737474187546370797097256951391703695858431680854105480485856640879455439814476774010231088608742880841867723472950428257272281316422061563246076103076500738713290496245778801810116202647289586237206481096589828552238029960623319275024374231130672016880555788377475274172012711535405521401341994189055671009390370876057670210737747634739181956566379950483739553421515645537642374493881970200849043163737927517815774998720905789426052132826454733809140564391180126798162872489488187141156902252423682807589204905439528808833240730078008562196223468724352501531743045094705968571418854036883519402143155460719412433910020495031243425300106867347090360985799996414738371421253461131538390561570090210020674200016531105025133154838259458626764441147393788513303954688022949011159400277027255706049917301855080759297090523978114029100381397055959208086193296001357708200479903066121486364876453097799818949481021768172097651448787173624404051331832683855595587830663794822318160823131744597670120828360091357527469656609989580895906609817668954632303479021296490009788564762990221888470382357752326222791357120181115643442794348739764388795876549465896998578024820335616789977932465224855413867962263739274042332284857954276908847461656704651756474936082167551077523471094452318156013144748701419682171121102492378398762227036001079888670072549720639143237191826066193440389311995863064279995383546990487051538636787022530927972414275109146307249521097050884835271060178509951310106364005075346717711674191678901735906305456051780535054796579619257270763624760428298743506122659479701894762910938464591221599457671695659353113080065228182901036452296908968691536540690219654780472847196)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [93911516579318920449062060578263106029294845871085]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 494 s25 16896 (Replay.Compact.unpack 494 16896 8685678655635980688574772854489119918511674158077295139340810505466501299551675890838543614456982566679869287354935250140846277353380208522234161312198488312743294189016831502961393557070007131674602322848781324845112229300139145606661182947251426663931664204076086320348130550157524409103978232642009515674011687986294604130837439708058593580337567527634164554852235824451171280411467039780123277232881448684915683865419105807385642298807270641487909600345877933045296065964450028308284136533454550885361257526243084733597529745685352932375788519202656088953727088938469978399309794611412723034445861115776523703353463565854839454463255035500765089019227276842712060195880018491333318987592029547547346322928886826389153201262903423372192077100002585915061172192452925293604748871363165037896301299025951889294795878487703161847563682875640747197298187818971409335694877189180624297259116186075083582863072852219507798014029834803351003656430640947746848601188952025501705387980305346510670391421262077883016839653058689184680801726733245407775436222551627352154325773742768070708928239362832579201190658652826499918203577547562440017204006570809988778015533660362337056279837575036840908410632000197091085069357617272698365720465799396556666168173797689672112159536342622217562495904905301949173132042456852238372380697729967438187575644481838571696836387828241900100186805392371094088749048390517853898727362125554807875848968504509635851198215817200449343291275104606568728554520070921980736177773313598151783674170730529342485467743445744044054820668696937088970782822516568928679343287341148303725353838178822715787647351224596745756562511203786937188622558118010904439185456480462203219555660971106942205496820595455432098601114515518192473732893737463170468339583354310299536100289706406824107047693109777176780942829502449237194956061342377734837288567807576528576601902401245751610271053645444121552618563239000013784626506931772946976095539819631880911919280679580684772498879607879014851704179491763088311394979369562294003753629799870323492569925973378006717349649746369287774224952194106800772065784224112314413408555527016938703844704096642802548396219160594013289862314395747769729181605819644076420955396846496827327006975402085339126181858943582788415652037751005209478072982463832567597473737959835036794729364466146613824562387158645498887000191619404191143232613982339089978355235071915878398647647964530383764780549973294532991022186770849722913937618395856587539082072515460267815996162746401840204873297749372493204732208171078768194650793915856875387697457887234793225400025386846859450029581491027793213185777546469721901648459234397299321976730468795698395139316131492826594644352166256119970665)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611680659216764326225755105050360682285052485903056896 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))) 17389
  rw [show get s26 17389 = 231584178528552284187732611680659216764326225755105050360682285052485903056896 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have bit10 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187732611680659216764326225755105050360682285052485903056896 : Nat).testBit i → i=29 ∨ i=44 ∨ i=56 ∨ i=63 ∨ i=65 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611680659216764326225755105050360682285052485903056896 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611680659216764326225755105050360682285052485903056896 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611680659216764326225755105050360682285052485903056896 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=56 ∨ i.val=63 ∨ i.val=65 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
