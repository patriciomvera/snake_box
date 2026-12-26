import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (leaf 2348851203) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 11545744547843)) (.fork (leaf 20342374440963) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541666164741) (leaf 40134925950981)) (.fork (leaf 40134926082057) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 7379454313395251101828) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 114910844559497) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)))) (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 82814444134824463330082835)) (.fork (leaf 85222151577731) (leaf 116008477155459))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46731190509573) (leaf 83418980840614172431630340))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 30238247673875) (leaf 30238650343447)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118208171548823) (leaf 7896026202252887867526))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 101715094462613) (.fork (leaf 101715631349909) (leaf 101715094446217)))) (.fork (.fork (leaf 119309428007061) (.fork (leaf 101715631349897) (leaf 119309428007049))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576584)) (.fork (leaf 1269787) (leaf 17044376608787))))) (.fork (.fork (.fork (leaf 50029859676187) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 85835946946058649289785356)))) (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014166282395) (leaf 122606218076311))) (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 35736342749213))))) (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (leaf 23642117529603) (.fork (leaf 87650737709102135901454371) (leaf 94019318472835)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 24741763391523) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 99517145063587) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239321546787) (leaf 30239724216359))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 30239724199971) (leaf 56628540203047))) (.fork (.fork (leaf 96218610196643) (leaf 127005338427555)) (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716705222821)) (.fork (leaf 128105521160357) (leaf 6789194545579406164104))))) (.fork (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)))) (.fork (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964941) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 97318390292645) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (.fork (leaf 130304812884139) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))))) (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 25841409253391) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015240155303) (.fork (leaf 131403519221927) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 35737416622125))) (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 62125695688745)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969)))) (.fork (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 7084346957107568115856))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (.fork (leaf 63225610002467) (leaf 63225610002451))) (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 103915996881045) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 1515577) (leaf 35737953558569))) (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953443865) (leaf 101716973658265))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150449853405433495704) (.fork (leaf 105016045559979) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 139100906021045) (.fork (leaf 139100906021037) (leaf 139100905971885))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638307647519) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 105015911243935))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (leaf 9371810785588483047582) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6912925767) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 15503777927)))) (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 44535120453701) (leaf 57729259987013))) (.fork (.fork (leaf 40136939708425) (leaf 48933166964745)) (.fork (leaf 114912455614661) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59929625469003) (.fork (leaf 114912724082885) (leaf 130306155323595))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62127843418185) (leaf 62128917192781))) (.fork (.fork (leaf 62128917192777) (leaf 101553901350691461298487368)) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1728595) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785941)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084)))) (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 48934106488855))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232641372183) (.fork (leaf 119311441748167) (leaf 135804250415303))) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 135804116066455)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 48934106603545))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 103972048137830297584074776) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (leaf 1794139)))) (.fork (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245066955) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 51133398294557) (.fork (leaf 68725718605853) (leaf 53332555767837)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 123709890978005) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 139103053766869) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 9298167940976811278492) (leaf 1826911)))) (.fork (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 105784551419033653416149022)) (.fork (leaf 140202833862875) (leaf 123710025195679))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371950412022486253726)))) (.fork (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212113) (leaf 123710025212065)) (.fork (leaf 123710025179345) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 1876069) (leaf 59930430971973))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029808136231) (leaf 128108608413863))))) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941)))) (.fork (.fork (leaf 57731273498665) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 132506789404901))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 128108474212521) (.fork (leaf 132506789159081) (leaf 9150666052579047833768)))) (.fork (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 67627415068747))) (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900334283) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279994892218925104) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))) (.fork (.fork (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204310421735)))) (.fork (.fork (leaf 140204310421719) (.fork (leaf 9372063017957162926262) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235))))) (.fork (.fork (.fork (leaf 69827243696219) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140203773386943) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525345))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3293455) (leaf 3457297)) (.fork (leaf 3490067) (leaf 3178773)))) (.fork (.fork (leaf 3227927) (.fork (leaf 3326231) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3277083)) (.fork (leaf 3391773) (leaf 3440925))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490077) (.fork (leaf 3359007) (leaf 3359011))) (.fork (.fork (leaf 3391779) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (leaf 3457321) (.fork (leaf 3244331) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3457325))))) (.fork (.fork (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3350935)))) (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3227973))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3244369) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3539285) (leaf 3178841))) (.fork (.fork (leaf 3277145) (leaf 3359067)) (.fork (leaf 3277149) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424613) (.fork (leaf 3211631) (leaf 3285391))) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3441023) (leaf 3539327)))) (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823))) (.fork (.fork (leaf 11543830572) (leaf 12214255623)) (.fork (leaf 12214919222) (leaf 15301927012))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312))) (.fork (leaf 16912539772) (.fork (leaf 17046757502) (leaf 11543863340)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 17046790270)) (.fork (leaf 95667175669776) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 86871619387416))) (.fork (.fork (leaf 123155503644696) (leaf 136349643374616)) (.fork (leaf 95668115193886) (leaf 100066161770526)))) (.fork (.fork (leaf 123155906297886) (.fork (leaf 136350046027806) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 100067235512366))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 17046683727) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 0 [1, 16] (by decide)),⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [6, 5, 3] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)),⟨(m.upC 11 1 [15, 3, 27] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 19 (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),(m.upC 30 0 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 35, 55] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 6 4 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨⟨(m.bitC 16 1 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩,⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 26 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,28589718409228,46181904453645,46182978195470,81369497767951,362875617185808,433244361363473,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,340888606314521,464033908625434,464034445496347,393666775060508,85771840229406,94568470122527,376077273894944,499224186818593,27651706914,57720213540,62015180837,62015639590,178140481753129,230917039886378,160547220000811,195732665831468,459649822396461,477242008440878,512426380529711,442056560644144,398961164933269543421546546,58794086451,63089053748,55033827381,63089512502,63086891063,34536232497912903700537,204530908565562,239718501879867,459650896138300,521224621297725,486039175204926,521223547293759,521227842523200,486039173369921,521223545458754,21745864772,25503961158,29798928456,21206896714,32174977212080062009419,195736424386636,208930563919949,477245766996046,543217001664591,490439906529360,472846644777041,543216462696530,208932176760915,204533591281748,208931637792853,490441517404246,486042933760087,486042931925080,490440980271193,244119231500378,512434432610395,508035312357468,543222907768925,543220758188127,244120844341344,270509660278881,244120305373282,525630184984675,521231601340516,521231599505509,31947657318,33021399143,31410196584,31409672297,31408623722,33021464683,31947067500,31946543213,33020809327,33020285040,33019236465,22281818226,66311590003,67385331828,65773604982,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,56645750912,302267762492004626020765825,274909317206146,274909316681859,257312835670148,556418657849477,556418657325190,556418656276615,538822176313480,538822175264905,538817880297610,279307900653707,279307900129420,279307899080845,261711418069134,261707123101839,560817241297040,560817240772753,279309511921810,274910928015507,274910927491220,279308974526613,279308974002326,560818852565143,556420268658840,556420268134553,556420267085978,560818315169947,560818314645660,560818313597085,552017925607582,552013630640287,25962752060549764190503218990452897,374793864665728548109258917,295012731564574974149791911,24015403061363887770891570612670632,196734912055399041382967610202922291369,2525699939344351588941450088619,25962752079892577304352679485509805,23909610725211147210931,2416152757,4026765495,6174249144,10469216441,36780085435,38390698173,40538181823,44833149121,3490025667,4026896581,7248122055,11543089353,37853958347,38390829261,41612054735,45907022033,120959970414802,120959969890515,411265941475540,398071264547029,398071264022742,411265404080343,411265403556056,391706724319651455163306201,31289353326164871090394,33650536567599693697243,394124871286943072905269468,33945864629959086248157,191337842970846,200133935993055,186939257491680,472847183614177,481643276636386,468448598135011,481643813507300,472846644646117,481642737668326,226526510551271,235322603573480,222127925072105,508035851194602,516831944216811,503637265715436,516831405248750,2525699939344351588937154498799,2357267556681259372349974155504,37635807919851809476850,257527913381994995692802292,2079965361398734984301899256054,110876397816,114094936313,461828554846805744978694395,473913975381508598435877116,2476177510334555939557612818685,494455678061052546466844927,2297839181240535331792960917760,3644784427818549221701916823809,2367220645020199975997378334978,2060145022143449308805405741315,2476152119350389026210031046917,2476177510334592010144664064262,116243075336,291385511383846930658562314,461828554846805749273661708,278084965896596592349352208,31288614639056880046354,3268312835528038054057002471700,291386101679666085457367318,110874038551,308311653576219430940381465,102284431642,3773395991840173693419877044507,696981374102783336584288512231770890440988,113021522205,1862087914042038434918423728416,478750269027835068952154401,484784271504135513069195555,696981373615926277934134157719443315626276,37783490022612003590439,2535609512110016986025940717867,2198811231504886504404969623852,162185370026511246986551563982979010861,113022505262,27747218134252147839280,2535609513438380717716632736049,470287788290532664729211187,470277161668759962972721461,67797605706495997883648211980384342329,3070244840157428127491185905978,302266581756288517379789115,111948763452,309522645611327497235796286,37783526058004213338432,102286004546,111950074179,3525801946881099906468214346052,284125610047548079492993350,2357267556681259363553881133383,1881880445346907620353327534408,2535609513438380752900200042826,2535609513438380695726400180557,24339961183164980636176186984206671,309522645611292299977789777,114094805330,20771713137710892578834817741558103,696981374102783336584288512231770889916761,302266581756288516842918234,304685908918637764114682204,555392668548685884668290331002590109765982,25962752060549764298607202233389408,29856974740725743986936139547644257,29856974740725743986936144111047010,696982703330798953933988280747377105998183,30830530399284500837764638853992808,25151356598886822673028006196384105,308312391481982579375968618,86177976683,3080073407070967122474071757164,70456386216624323759461067773664432496,23041728506159402222755218484400497,111946928498,86177124723,115170382196,461828554846790351815905654,30830520495764186554687255288385912,116242420089,479948568225676996370370939,479958604479581744309408126,400169500385016218778800511,70457359891139638563532955323616924034,110873776515,86177714564,115168022917,29856974723800339231959038557589895,24015403004544226530929624579445129,305895130246575282252059019,25151445798269497118827035401425293,2416735828444972180940004954510,114097164687,115168154000,2228543549865591483990016266641,227305210955793596409876883,27585315141253940271372237661835669,276871759909884336914338199,25151356598886822673028008880935321,3763492480676610742045980365210,3783299521305122776637540635039,3783299521305122741453168021920,102283252129,3367345621852282965716307153314,102821302691,3763492480381408725488492253605,31289353326164871647654,22717170333585490824875045145940391,22717170344465971189690463112794536,111947452841,86177649066,3179160593728676871368181158315,113021063596,374776154674522877107835311,3070166259093691429063660081584,127895220370994013727906730510039206600894300590515,257527470516024240295743924,2476177510334501825987165655477,114094018998,113020539319,110873252280,3793203032468739777818263032249,302259497341767517918794170,461828554846790343225610683,2416716485041508486718147039676,37339633152170875228606,20122260008790461174800590100402623,696967412583903376551116235834102146798017,162184314905398927747515689559831187909,295005647150034184015811014,23041728506159402222755220095013319,3080149569840360739476367479240,25962752021863695313052503131984329,164844231755415715664759507428583412172,34831632655246777520590,111949287887,276877368242553078756577747,696981374102783355927101626065837685215701,374784271350003903954096599,30830530401702795198825277953577432,3783299521305122770042350178777,32470161148251430588891,696973397761173752458366480077895551160798,29856974723800339718409370964759007,299847252287594820502065632,37192743713720954687973,26043881735241000870702729293337068,299849023175008303359234541,295011108088938300936131054,127895220419994674564521869248765150071068923040239,36601258895891119215089,37487062721259958669811,220050178208687569570337268,257528946796050265823351289,23041728536384761322409794609123834,23909772878986988360187,32321614270791040504317,696970071039894946381681397786508253991422,25962752079892577412450068075024895]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 243982802151967763366324051250495997371385269043356995454206618527725593305368353040934106490456590012294141598394013962632892355056823848866157809791287549105367264589499245241738553430034752223401965163278239913955301390538598303130113252007032379493338190090626874833823722076209593101929222939494805916417958663965037588614964090005491793185430698052496111113377376933831585402731303400136939863422491234230465459492493254907749886189069398711841637318078434827917328609337192645234371060479365753954836673870619926886212898262916681902766002149236674541740463614599891633216344826041760795038998049655373606749059624492400640848349865399407948350465810095629510009773546038350231214864180020403950981179857484043592035476878186986097740147403250361678420364707638929592194643235935385514200128519401161144514610233595305382199774309996521253846765069388906318585416483987100310934553316985314002473800927023918423943022438891298919320565603273288235560080357812046529863999077696943314149449654642377393187259064302271283076642861568384396381918741901330157997704682634207000807039456023990764938756911703077173596155098095468284831961698165284179597487462186614361979652733184835608962727474315112331015327801125162601253640955345349952725107423693084831834057680941205606123010893025653684669777087320269664519311387071234240088880232238271499221703768160187173758293707724066290481056499308046305366281311820493741746748341854198356484664050288789609364236448295124009090156379501199694371882659388156772528094575805518954754017386332722328575793743863963917393421348956970065048870357306107020654738852941130083829200295926587396860739715117297936206734236329308044775781059973158646738519392213657894749019161151229381683062451636432192027790776057522072800548607989205700877567356644250905880551182545803884122042123904925746635382490542250443643868436222461102596715416020349415214529775548360793107181986094522368557981663566941324423791875293164009840872463372553801123452147769508591136312214898997200725806130959859459183069354699681850178528154799510252271738415867165359945088227553731638585981499199956908169165233316759992219556023552697543078321199178991525179130820939601709794205844478783709772012143188263587397316919295940406365161312677117642236250019519818080043116171726765485332549592367175102661446111797272427504872967880720592250581666602798876377780676446917457739651725605724570426569004333812270845017641730106158291795866775250654244696990714863936973402704459932457865089544922422299322971269954641464087720240149561353215458577586954611554350707420764664402190615036554560687860410660252371309841375084220829609748329403601724497250708770257645225048172173642283467410299101374865561472575270615972134026731704756699410646619356379226792623970780709579820930915385265486484198313253226535881849619899067155364399427937088170218843787366131846243421101258239064745930404230328020492421878185305420871843968942470406816298031975207357235932158761692407190777328785638472216560848606696102957507401360270248889200008234257030732123113523093997316835885341390409655730483243377172059690794990859899637184619452514271867284881783846816379401169006594208979723299536258484649611803060728413901268338558958737780000783644078892537036196183513193500011985400198674660554039155277506068247572662155380930462100439758739016287513962549221350066826413797527486747776874157040443765611692993552215782195760071540289300105647921246195303974301584974611800763712710205829728168631620405819192710189617758783978166942333437290831788226254416450031220705100509890958030734637897507998942125154138236466890147556471330524283027188133484886941373549650110596098501316442550597762687454224418889941137541540126050009935693014245697432897216499450450812418269683148137816426611653682579604878758367034482501383267528034485605299776125662217723020826666201507614371614997980342368566122682613831012462425544107129723654588290184495961047300095699316822805832043240724256951056399877586890618368487266761074897495366506754524506741851643362964326312786985341960405115596105451051054756780285130410642220265248676640222130283059279613189110506495895974865139463076870960906761754918315338190930073704443837247516534489225902038551060124949337644885366887644748756155279106750801772546)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3763492480676610709047746138624,470287197922664710911758850,459410703171527897864081924,25962752021863695313052498836492807,85080896402675740690495679971961868809,680637185043761743939122031412482794525194,85080896402675740690495677771059335693,25962752094399687247816819125555727,374785156793719442012574225,468280382616925646485327670351186534470163,2456363215413292520407733899798,308312686791968951767929367,299847549129044782556647960,2456363213199232814432225333785,2456364423453578312311193211418,2456351122908090945438878536219,2456364423453307997377504481822,3644650234838908650420291539488,30108185147923100733985,32173968282603196322338,26861594246142497985059,34535439789602838221348,31584104809011551474213,33945288085635041661479,31436639013189729227304,340930363831959589640278570,360275538129070279925764651,336094069753274360757031469,423138205676134613663027758,253902021312832249476518449,406215605402765844656951858,20122537355722787733022400690524734,3763491271455481050856539722303,2773092083064675681564833223232,67796956609947007405797159546214552129,493257378863210619048628803,4129886453165805148516367045195,475123491568991181428036174,106578022991,484794307758040261008233042,484794898125908214825685588,108725244501,109799903831,299848139496921537030394456,299848139496921534882910809,299848139496921531124814426,299848139496921539177878107,299848139496921533272298076,299848139496921541325361758,299848139496921531661685343,2456355958758781290726582588000,2515794007967389640124266189409,2456363214675134469894099702370,36602556090932803670627,2456355958758781268736349704804,30255578934535570723429,34682797512225863111270,4863988756925354601,36601475095064464855660,36601475064278139277935,32470161148247404024433,20284865968075861980141896930693749,2416677798529620899475105157751,276876482852898319552909944,295012731564541987458781817,299847549129044791415018107,2416750342639167902335458447997,2416735833167861145145346495105,2525695107773648276458404778626,2476144861072528324441068769924,37488252071820866032262,2456355956692439659128314139271,388083340809480362934342281,2228560484715800079741590737546,2456364424043874131469481546380,164843258011563671911609663380092883598,295011698492852656843920016,302267467019816075650634386,27156778182317086839448,2525624985795799388758018593436,2476109802223759500195002421917,3070273862641348312204681220767,264782796933714012697236132,308303831273901288814613157,34978161647371867460262,2238410805652363463629657445031,295012731564508993519981224,3179141250915274771736566567593,411048357058066173695496881,696982703330749378297483459456909171987122,696981374102783355927101626065837685740211,11062400221753598431392722614201305471081255605,10385851615277841612275916682859190,2069153403604909313644324564816465576989368,2456336613879325851451945390777,2971262836539134610507591455418,3763492480676610673863373525691,28883389355890008650011861386039997,229723652998950395410485952,2387020430027524740010880537281,24339961177118137820708011818652357,2416730997464582686614689026758,1393956765381442145305264538322552485974728,2535592584787124932813792481993,299848582507047065606689483,37783490024808610927309,309522350535433726526886606,309522645611320897482625747,287759176754973586400645844,4107742508908417749,20122428408535078958771734899856087,295011108088942715088802520,37045314008291889779420,295012731672674566862410462,272040779520359225272963807,2228558065830944903022669632224,2416724951802412882353000190689,1350402616419696121848993155078676387992290,20122002480990677818005080740991718,36455018197933184127720,25962752096817538851017280992875243,2456336613879325860250185896684,32764840562511371801326,2357267556533577324573147828975,309522645611320887280112368,29518339723916216668913,2535592586705766480249178591986,34978918342278345528052,23041728512206245164304390127391478,309522645467170511610942199,25962752060549764262578405214032633,309522645683378491520422650,3783299521305176813237878625019,28042438110221288936193,227305653569584767202824963,25962752021863400093072132722430724,272040040677724198036312837,25680714168521618854663,1361294311509821439230304967554099048092427,290167581445112009000784652,2535609509748473419229479867149,33208084954392925541135,3763492480381156550297638572816,67797605706495997293460516603259196178,2535573241531253194588764148499,4090308651047897084812523442964,20122497744059382294042492496778005,2416720116099134423836301366038,2436561009897618968197820125976,276876482852898333780480793,309518217906306064357266203,29856974740725743986936139279143708,304684728399169200084914975,1611747450475625213286473300916752916550435,20690514167402745472228194331530020,28883300220580402643788181124977445,2535573241236033231802486788902,309522350427382521721099047,170161711735168055408441530758008148778,3892234614885201898028365321004,273244834714925284021343021,23041728512206245164304391738004270,168167626213903181131345639724951933745,2080011867345974132072969990744461946950451,37634727000958949561143,555407955725550533873889756378362844353337,85080571794990405781694210867874370366,2456351124088754623750327767871,20365421138231644363140675460993857,74445774203715787254945616538280203074,5709671416650001251754816520731342320740635460,2535609513438380730910772794181,374785156793719442013098823,3070240004454149668973682398024,3763492480676610709049088316233,3763492480381408725489834431306,303476982738862713738105676,309522350535433719547335502,24339485793635942417321298967958351,2822654423304230979103673422672,164839525671818093968869165560489481042,299849025120596328805864275,295009779797257610433041237,33059303711606328693591,25962752096817538851015077942563673,2337456890013122232409830593371,3466348180898894686956422927197,577178715886279451109385750502753301631839,19797493857452180447155474391044963,3763491271455481086042254512998,545394010100585,170161711735168055407612831043176633196,25962752060549764298615998326018926,3070233959825051595825124316015,2456268906801565083612946895729,3763492480381156539303864472434,305885979526585640750289779,3179178727911263133164805329781,5709671412660369727223117164495756429138105209,295005647150023188899533691,2535609513438380704522493203324,2535609513438380717724418380669,24015403015424706445376282373133182,3842710967208877047999453991807,11151712112846314364934975364545932863846323074,270830670784978366701147011,19554233678300153756698561294373764,25962742157029450015565003040396165,3070244839271966386558696985478,23041778062448813709110373809427335,579285906007988436431581652728403278976458865303760303301979673491,2476149696628070683185024570261,2535609513438380704521687896982,2228552017806835285576793920408,25962742176372263129407868882031514,2476144861367676229619079418779,272040631477986096472167327,11419364614029373567392704504228762869584106402,37487819466748268155812,37488107906035924112295,302267762492004611255800744,615300976753017211059428764651775691264938,285334093019179959473771435,305893063778893483495560109,13827159004460654736820486876101890863656539055,16950254236503935526301952709224730419492754352,3070232750013770233668269216690,213351479155266679680882796648219743160,25962752094399687139728229582410681,3070191646535903336276329206715,3070166259093691409269766525884,295005647204103770776638397,295010370201167567222084542,20122309490118501878728010797683648,284125314881608709078586305,257528356446190115056554946,34805427028982903952681496392340419,67797524626382444011397843746247807941,2505890488686466570416450966471,3070196483124643542324197757899,20771643798562173472281205239714772,34978125583382422361045,13471011354342784740519850506596333034716730327,24501794604991983818438259325309913,33507511276721658901699567054590938,3169263123504034417097611056092,33060384707474399073246,2535609513438380711118757663711,27894846130026611872737,3644650234838800546445638767587,308312391481989175639512036,4090301392622498481252409873381,10142324010852117916111627854058476,411053226980487224038822895,1372183347169914200114682729336362161312758,22717170333585490806856248589947895,276871759855834540557341688,253907698650631610280138872415893885947,33797822254624552358909,299847400960540079474611199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 512415610162898222901856094580414502565461932859261830876901455682342747857489725652658158853281087843377050275906129740788941216461643511944893550610941276311113710459536773379948181473804294317391229037785429820769542891886241861865817182620502455007904969760381066241118160298311026605485088924231368097299548489602709188605413188673707660736285021241944311374441493291786422165228103196011593437712704872314738686104844026353256154387914481819295322774785819620961253912724892685142369625784239588038528849700882891541753357595857598353324892873165485586126827227999043709432033141284244662149863181713735555884201441258719992081757451703035838850862493289545050666254922780632861951469984665655844989320738417780415855913737081208597705312578765499592377316081697217374289479836838847652655042884768858263330861474542167510940218570468191298980549589175586903372351392303777806827192923691947861248941435133359170331195782836304795254546928849351250717194477210999451177213838587802803590565290217601640667025830931417453693958288285560924890680180861424447278733440271700976670968660330409528436026197751146381297001298176091347809281307480268588350107912745754494549924711271410369984643550526585817932580517463750934360630540376337971383299578147558512448887005741285921390495592957615636017353962339322797337592679608657543767160235480912691837992080548253258148793767754196553072030845305680836828299549557948719435846392092174980043175488972319536446834918290399447134465872160162366901361969825802604961340297871761511986503056265089043894519890526769151715040016014358170960715229474552774107496141043292052779327686319128939253572086688901089116960108777679081876833397480072864727680505338057711662207552083743483163895462474135395879447413916678010619828721364216565603469026680515923825638122979085782729650033816595714821695308399974139030966324937506887950010429097085132598355176143788221105165930076320161391249728090507681486051333765087422714928956376792355446814541395845873243673360592882015941396673955359935290079923932196342130459671963107979722529310447873009654077050809677688397149734691623685247804639982815347261617762598899526382736126962947371258554541306043847149526631292422496777838419069136380201758879619864492917107922469925978984664592441632727805899500788622652637709775653193537700845378518025282407432833114782010796192963252879027615831682002443117290447166363942479467369469144128539539933898815988012549646342401184107242333744195237343658537201715612781150741119697010272733991003405131643250251988262068414335391805441777852689401384102486286545570229084464483252297996901517192682525245344622964642187391382638336172299188642630270144921907417427427096894464690495086246218194058609566095759022101836624891675351369159503007025411906023763879749480184485455652447175040861730872260740704706725634173699954463330685773058793862386669744992388411583565841108749453273112044336565862714298071706400898516187942652803896293431587172607191713676832228884839861276440822265083531836962101481421812475392180161563130596002619427051145484256996181785505370317625779442191492750809200514688047560284117623760074945093626669690524493142407283747610280788111006870152940459617723636583396252453419930892086898730849849709438716119776526250275490751156882122312786656930514783284983539176127855132449084921391645195144905748476288278753599883435038296683029485418839887389922665926100900050165177354857547632253898064702887812711381529729091939070287551005080059896999192210939169228647549828679224380205070420204692749678172930172710640294063881212388458186058874348836484670629615110661872375173515553077493708398588210375410570292895682440054054990472280870970380077216405475324238260121343719267150982551240449822239099537062401063982429003376108724719170617257605132631444928627454051719480372583986565040911629158748388944778398340127121522302140799907255184887132561468076115279245665754142563212891271580890218543333374379673536354)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [299849023337181875510744064,25962752021863400093087526422352898,32616690140372225659908,35422018535405181604872,299846662153929443692811276,307104351286022945397314574,680645826161727554313344410589044968657936,3549205980934083601,35421856282648058958867,2525697529314996650213247816725,31436639006588096058392,37783489989615380239385,37340461887071689806874,2456364423748726158127923991581,2456268905473309438313311769630,20122586884206019978608325422748703,308303831273890294772241440,276876482798848542256010273,295004614078322860752016418,264782501767774642820322339,272039746358481350119560228,20771693324626963062222990872417321,309522645611327484350403627,309522645611279105838257196,459410555597559907776631853,308311652477198167364375600,291384329711228145885451315,264782796915679820830970932,3525804362961725590651708675125,3525793483957514632296224035894,2812711000024906160495431029815,3367348035571725408464978875449,2812711000024906160493820417082,2990941722028486155076035449915,24015492193048044501874462109602876,19797890003100454939208970683388989,9087618921352024811390322480583742,252582202588480234453816423091140695103,253907698650631607918955630976775787584,57163132643667681455728475384666264641,70456386216586847059251190246918001730,85080733846238899944036504130804290635,696981374102783355927101626057038639699020,15612209517943605191394862202922440310777484365,15612209523925131172426983630989572082039034958,305890702577699229794440276,23041728506159402204740819974919254,37339633152170874704985,276871612173769171545461850,226095842306254599969641567,2505890488096026644871816942692,11062498237699132721466895818275778641971123301,2268132247813176961412035646566,2505890481159294193659815924839,299840464011891867379537000,2228535088418015971499210839146,1393958759304575370659509454708578983220333,2505892904176598281485359748207,2535607094701207700931704886385,2535607095586705494857716995186,6277850114848979689464195522527613573491789642201803986043,20122002496708484432530109655422077,696982703574187846202461666431055875576971,691534862065506381993547226121776928298125,299840463885670129385903246,307103760846097398615807135,37488324114002409985188,461847149182795861154796899,2416730997464690779602815685988,2456349915458028974459070453131,696982698705854903083654755735878830331276,3070244840157428127491186431373,35420847241015636301198,272038565226472660842091919,51428099032122132466414863615705579010877504270424177642313104,430393531643407235837728146,19797890041790804217986280237176213,299839283726515924628968855,2476177510334213595615309436312,299834856075577276946224537,35420883443539787683230,164843420389682744896333567739530319264,3070233967941727076852239111585,1350402616419706028998150932270231980873124,1257898208186355214924024419749,2525695107773648283055474546086,308311653576219420471170472,3783299521305050719057461843370,960849276335010646989219394831348487276977704111642032,37783489987422799664563,285340734711847580704871860,299849023337186274901235125,3644784439772309608445980972470,3763488851832612035582506210744,309522645611292308568741305,309522350535486500937536955,3763492480381246611295070229948,24339485790008722218605243905119678,24502408684908899866776931010024896,295005647258153567937762753,2505890488095828387532166141379,307103760557867022464095685,2476171464524974367268951889350,307100807313368986607195591,35420883269812655265225,1350390652069531058519619459741370296309194,2416686261453242200228716778955,23041411559657060924858603296429516,85080896402679367467954523859485955533,85080734143406172115689785660422919632,1053714924651991962367140609291533174364189976364357075,304684285785520993186747860,90621219682750949649659658473303606031467936749014,33507808469383043726390169877911001,276871759909884336914470362,2416716485631804297076852037083,2030447760270347919835995936223,696981373372557189079511717144487114216929,11419359170842597047496374404104536688644855266,227305210955813391914636771,309522645521213707139388900,309522350535444721643165157,309522350535468915193943526,3070273854377098878590574171623,2971255575900451019048085755368,276871169560024183193867753,29856974723797830474765014058440170,2456359587159805794897868101099,20121943073167861579254733379212781,4090275999424091667344141686255,253902021709162212166833648,2060155902623273661480957253106,3070244840157428127488770414067,1350402613336522240233946066489203585816053,1377627863255717949502004456877872362821112,2505890487653160671930281104889,268405146651481248755062267,45749042318667342386685,2822581878899608025295053919742,30992789678531565876379095108883967]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 106800390353132746767116961599404837850965251895401905284103565653507939396513520745384833644685974516753449833992491774423736651972077193560040833444689155215937767633139145537214629531770488454690326928434551367395750896468788860118451368705772518152854404607514269268842749212656388754773316723365772901303348826696478187546811699819664282689059149320296347513406696224602937373725474265364893156931644432483139387162056171402295056658598426242990521814848935159167312239970232182685101075489230820344693558179838765549548241928187898244211913645918420630990340720961349251236839291305353442661512079713750811027284984027878324901815301508542911961526578813342663997932187760828075329381862959509133940977926754000748210104007935158536576550337524941026204406136663295539997473312887385860954148094464202724398543794072534569258503554573179473422573042414052335564115951722123425024580540746786128171676480263123650049323618484931244513578297404038598184885449062042591231312833690063300227802326580365807551127656493820401203113249944522696419995467203190650839963927742768778251966672575123797483489490488798375035633636730082561645317708846863080420147663865711100982361893853940233246549901888724245197453885794029939588382481136996185122223832975428218968699081430849915880140523142176667460528119420764618617254663273217607323418337634770853804068414641103972551305428151247464125900683327261168755695122902485624708831634356641692636652662280846694794937412841191046470715384728734793192761546037735361409305909111038580577306692951006393045311202117999741520443248862408834963061493584567632641341551298033542754370244248343124761428116757850646396831411285133271752453408145820508536153557430764696859738188739338934943868538779023547323045012637069561033473352927589885309870165331513269034990362437579391706897730088163873713971656992200752018479963564822751175107690059783792560477388331771460604356848511945283357762728848716590317984566965624289352658352288879423511864162028706619367580330307083890391259287778251008043142098806291682292878739559571059327317786465304438375982429329239049442454966423804188898801672256529499484197550195524554694200154098415543245691360905591295100547950012527836426477221679392960981325033160469760416317828606010858973800435767769367361577699938247015735944922837350069840984018172090880295958237847587598382472387508383403804713188904696575468603395229397069220195021075771561821106939050653795613124536873133344166072843659924348193460445430081444246313721191181009311752376274842834048794086524322314575026953052612964153229511139221147133551964225181087064612501293653907721676336886921539164801610331369466760379975802869921639817339056052569500519416053966819999459161379011473647434809021370383748524055226131479171833957682284098299132337716623728714675801661200939934325603303222904902975725579665169393299387671683554669794314016515734867200879184861830868344250057320842955424261912515314092746907775107878499259526779746338657989278973007031531921329042912547731560617777757195263481216897841664203668146551005346144914208539043869727433647539626116896950426318535601145950259513229709392132953923769498597581661913434602179719075793854162017167561265187131016185329376845016921173311784584913591097165097961874651766762764506038470132011973859669145008167252983772035808088612193975792365522752299155672639085686289256335480850560135941062197565499446203485952294779151058430)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3783299521305122741461758973440,265995560126407549630191105,295010370147117773816501763,270822702007711306288633348,305894834918598713490019845,276876482798848542251849222,305894834918607511730525704,1350320193898105833318794412369147886441994,1350320193898026597900216473178346660959755,3852769233568854683415923004940,3971611477340251189806238930445,4040936119541529680242276701710,3971611477341548384847925745168,3852769233570151878457609819665,3892383314827284047254381794834,4050839639854515527399782880787,3931997396083119021009466955284,31886404121111806336780658998679061,11061823028414500000455683847007414453587908118,1350320194222664001059068567131459384645143,164834008143267802652230161389550245401,1350320194222782857811426331300392044008986,11061850262967554843078675588382540542844802588,7871639446822841898076271062983763669404710566226418669085,164844069010805937528557847453176010270,1350402613336522240233946066489203585357348,1350320192599952362712704687319568204731942,295009779797226828402890280,56377825827973983311401,299840317266700586930935339,299840463885652532904367662,295005647258153567938287151,164841553992015084721425277990795318832,11061823028413282986510087125846133160458524210,302259202175828145889711672,2416686261453242209030447601212,33059159596418252838465,411052931922660649335395907,2416724952245188803124070225476,162184315222353895374032518914072778309,51428099032122132466414863615705578980646241780294062222874184,3070215825937757376390993778252,365111831775401148487538254,1017763438560579315503696056674242734803610174719465041,309522350427382523064325715,309522350283159571036280404,1350397299426583326841211017066968170370646,309522645611279106643564119,276870284008211258962712155,25962752079892577376412467714365020,31436620943808122164830,766338391875928671972361849880529758184147428488156768,257528946742000473761551969,2456351124088754755691723101794,31436566948994058131053,696981374102753636903678039636835883292271,419653481782048052054775472842162238530988949978024896503258846859,1792741509553738363145053378207,11374730415980063919484700934405597469173618348,374784271350003903954622156,3179184781838457049551477839566,579274657343784501690655370805927760746330578144090486994442524369,696967412583883564674636817351792330413779,696981372966730681650517068007222308411092,17282643431280419404746526927558361,11062160636376884335910285560286972542755542757,299840464462251830116390648,20122260003954167528436735651092245,30992789678531565876379096182626130,164843826057695158218513751464616925017,257528356446190115055900519,473914123135642561435080559,2456330566888990515668637718385,2763381998999017236546380502903,206050461220354868731374288618900461432,11419370059878338537382604664384069958098491257,20122259999118463997752442510645120,309522645521220304209155969,31436512846421143689090,170161630585714127508502509838741313412,28052040502718220424349874064385676881124232721677865907398413282901399453,51428099065048668452265008677642743975535398191867510834239471,309522349724713217242339312,309522350373231563583690737,309522350157058781469906930,309522350265145172526798835,170161711715324738592616913766474061812,33207976850400554948597,37340155633507915405302,27747164064665387046903,34831578539479455078392,272037974534283957713115129,308307963849053923833485306,305891440447448977056438267,247857392611126455057881084,459410260233429169751365629,2931578636846685117654940915710,164844069387171146117938346224124696575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17768948370108335786049767778793030136260057452254697307489917022543162298968352357082275549121894501636748957346553963179474395645479933351313209348240216983893674359346045879005932415643628056435820515672259520968386265916589884062463661673958996794210937133863766698598896854797907233335397480441561198143792598683416087433209853119942790066453811849092670425958634471431985858848773036247501985578864149193035899776287152293009709195090960532123770763542096372119970824113176774388812486467923483482259350197670523957325156535253201390461110773887764172160087102762510748460956142355097373479673423463489658470363721224140323366162255800066937371595115962237893399927513108810654663958106617711512440159437394012172287385844160324051157982023007224057657416332460689671101773529963341938806139274431882533110948023648211044413117501105424383008114685045594815020864819404580838106568136691255492521731318579544765671413937070234210928329623344921658798298904825710037226453533218346898634445389068979568410877400967871850007600539009599151570223342156695037064009059784956296157858404649020936244654739397818678839189792140898212044965739211309767476185707760825159070414809314522237388918838628069672951838897156242968853491802882163155247921212974427133898384573597225643209688031624238541751578709882968724060855295618650206505214322680210658730871023439025853656162308140000354897691836453046414942569468483397353714895055866222542300053228915347444395034485191364768562739704798318912612423197688092406590301069453244392465808414512950594148248475960214810152117925204843987730192091338759200728720631050386830633270815302644032145978173313864519628415257760525803580869861656628929477382808205765874729759794878238168473102961565022552547675444569572776343434868072586647891574655335667434598985130387446753350051760722145377162650628719170207830306554919677368757706003138101819425208529760953039171691001028897542855950315257321393479380589060744033831108146609879059833673468046159169432490692811227382234420337254850312107095676870690331351710819560647562329278643675730550188352297513223379711739041165517842628095356965545473301246476879079458412209178176771857941640468262992597900903114491857845062902195097444210057722118290458948121645690967211687791031029406077149417156464161690344156386534258670903066198128063837027202622733272749968751764544790026813055624060948549962618104682418320937708088439063534624971899031291827067697105890089040039151047073176831400249167764907402416287507548899571102824473255416743861770666023004284169024848479994117421980539379986917123868016127393941468322753150572491138431215928792303844176206828527153912538697794741252438487217657830918497871611582184405882504609680112732570762700421736071623792327284595574821955643467634977092504405741269890928177032506762871022955884366802812042559014887970466985768804457523426713076854925160944149047063704824781935101191182097583992212820317909470084944106341158611228828803517762383858854404855435056747582873584057882616888136136452576245975535995336761906412468167495279153996822263612319163040300270537912321991282815804036556102147405302947193357055121654986923529454522161138873600203561199071383213197146224532564977565252101685641833196367862244853610921362172497459248398825853595446450062178763877365204156975871002789377659826750636592)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10385831768339709429784969992771584,10142413171556249846133802480867329,1350320193898105833314219619854264301819908,85080734083956028926590880087207614470,84416120105873029470470410794578515975,85080895838114635157125884663571355656,11062160605139782976713992061709217566643197961,83086648671663730686843616574586230794,124238700996155162547383003198550839099491539425291,33797804233626825136142,1393964742371940259760529165070902539065360,1372183347169617082408320989303775372810258,10385623761771374396451268792031252,13827605490155627756061472145110518551251556376,11061823030408342004036573838197157172479137818,295005499630151183516178459,1350361401994602414149657324167354945280028,303466651949645713753872419,36602447800010035337252,2476177510334555939558418126890,2060145019782139935793348876331,286547299059944215389444140,299840464462251827968383022,10385831787687245000189298854500562,309522350535431527503632656,309522350427358332196886802,295011108070930515604150547,25962128096456822802554303682222356,34388838684908396353815,85080895838114635157125884663303543066,766338392098963347212122670748826078495876450479937853,299848582218779310354602302,8632032662754470944419705973442572006786995300586167900481,1633520197175838438906358083278916075559234,1633520203991243092319847142150470298933574,4169533181618947636968785844552,147561671156641343425593460808686704971,299844891194440768168040780,2416730996874286876269943757138,90618454270542344164768904158320796238928410712403,6081322480735799884908353499799491575454415071104434346343,305894243776030252389767529,20528254818029717799703176265079146,46773717399171626304107717749603101361889751472499,3783299521305122776650426030453,24339961177118580614634365438302582,742384378121917041553971082044726461231881314607470970,275660766541468859901909373,37783526007417282206079,252573441607618231214372233678394136962,20690514166193967136494161747515785,3179141251653378721865571801482,309522350535479910310222220,20771693324626225877095151612729741,305894835044734688770660751,309522350427382513131166096,20690563686205420350712288594631057,37339579102378276297107,276876482852898320895089044,23041778053987071111786897221491094,2386991415808124235677608483223,408121691955217816739491489739838073342526704836305973576324618668,1393966071600163840151183244126462530034096,206050948731102679141931473664424057265,62274930702154403671539020878663235849937484636734238503999928,302259497341767516307954105,32912919032622482004410,164842770837482347791009398005530139073,231611567637446430300343112976890029132439433799680679582985017777339291834871,90621219677305102145033042998292868346616934308346,4961038297599884819164781384579231002040586830866074324407879263787519]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4529236074972080169126480380460396794985844885014061041532836092266512143551942952372820770239209637812331092260975274763102758475206247209907539133712905726439187622928789143696567631919600861792097496402378770255560607209198159027790316641707753135138004542373230302348057469006977141488147002958984072470333463733337114259484179361655341856236440440260460158721389809218829519727929126409115216110261081351736232128486390786687913328471244858079863399930224625821151672766168075451097173113412737468270529415039185438035972886313018761285493695922876348147262146602641381545679230463851959653383285959787220589604835021699505712039545665541789367079378214744115515473689477372195017335752777021230098968641058818750542612749537173106435619936704933792331135195207268581220291091932005433498343301083985171476902036174871407297434621953261039869008080680965993442468665026509335872371041060869536875535115215351919922736848512260863618854027175842056480812426324837843761713086326807192856877798850657083336888935773327893700461784548173668001804755341831127848747558490531398116897203221438118159614746765771722107457236180410539026875477891145624996325501171367220686440580555869016998222753980596597306827695391617133364761410415552354858716601698761713302878269178465597517722468833134199526551923412621922318876378460884896439670138909172317570942174838381349503845292234017744305607824056943615644052240063193898063916720556924278801052328898695971692156906610399196434752843945829536433873781660454526505574477313190658801984774603699472287526972295493349257318533021980496809013361021034608066620525491732601543113669708019076042602244589228010666477688918639809841734915443809670381145108733949533703923780424832006412035774301590248522030265828809038617144124543479959977763069674224515694047415637270303509177794782028637653450484655571570846336793961640728667510995144864133308408596424645901280557744141113785608641631271648030195733426330108684665358022721976296461899950023024164337832993976119221138179533515252743133935716616037603244886464640969622406414553550595027634700059932808896216683882930442886348666544017914364023224809488616633716914782855368589104144715227611063283280980366250839479258415010537781367555184132648927714208996428965541825438310219603546840949596883935054130906605720853360314408071962953795385964761293643154552919180034349169429324050748834211696973616114293300282809731790416236488935244204936980976149794253669740724861867434793756378396955287837819702542740563241521389407522647275024866752124028900755366428519714710512658290880966992640355311740837044607972504631625014859552066464602291497920268257071656723249702532321431390455323100685820282319456603301240574957778189466204361646977691951112746664913649680948973781899274319312293570325796915766398191965754162004982775497594006268919386526647518591480916443536524375776627779235435471277923049548592720578998622506582829383975344298714285172221756466307183228267622568911931449500065778308086593495295668324780046912162970689861684596822932460222946912761931236645149207070637882229942964431013480811100184395550615012290312779844085215852020125998)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3451287890364323768369977869773789372266014560438782647432900577761892,170161874024155442759902257607710874217,2535607095290584693397098601070,6277859094314191815298575123427456415404129991661658086041,421298987271159476768558512006875442480005297051904171091860298396,1350402616338358482909352967107745107057309,28272963877840887679292426176484199087110702291915295698306482264676932312,3451289535868856569647366170521238196064085138227710381186808988736285,164843420340159092792231614479414860575,167502525319324692124102191981284432674,170160981320802880477821166983538055974,276877220794718876200475431,18499736590530773621099648954538793,23319422840687685442347,309522645467177119419145004,299849172856918228938267438,19797969280834093634738913020615471,38874464198342286430324364842038229433998250662903505601499141893484485427,2456364424043874131475923999540,299846662568260596524948278,3179108607999863956860702333751,2416686261453242204630790314812,15254224195458713541794656292772669,742348204885870213913144540709643251631116961268538177,257528799168006098885647179,20771713137714286761716787648928588,257527913670269359289572173,3070159005391055660314035690318,23204007592448571530990749651606351,6964417075428641393206928157983529838569284669926546217817,50221424189465466168427678117336816915289881629326364356942685,20771693324626225192460029066091359,766338392098963347212122532095909587421310448393165664,2080058390325826637983610346104371633101665,2525697521345030314090529430370,459410260233473144847768419,25962722369331634563323470496045924,20771693324627258210128156800981861,299848582416939879289461606,299847400960540072492800871,299841498110558060865264488,299840317194642985911196521,299840317122515023129090922,20122487784919772472674463681747819,290170534095339431124179820,20122487784920657916390001740225389,275659882268902548737268590,34535439787401395215215,232139881090491989481659248,299849171775869574106717041,299839726898788646740433778,299840317122580993826757491,299839726934861424224508788,299847400744367290379017077,299849171775922350664850294,299849171775935544804383607,299848286512355195747703672,299849172856865426070969209,299849172856931396768635770,305894834107862794666122107,20771693324622683417597876832181116,305894834107875988805655421,299841202746458109166099326,299841202674382922942126975,299838841383006718551006080,20771693324627996079891105183046529,299835004027876230550657922,299843858465031611135433603,20771693324627110636175567124568964,164839525701521400028544992068731542405,19797890003100454867122787192314759,20122418506223100055376832897620872,20122487783712470182761680596245385,470308744332135581471611789,484815854167511131568085902,494487260724428164965735311,479980150889052614869261200,20122507649998433804175453101366161,35421856179289668885394,11151712112846314364934975364545932863573760917,20122477881401967199058654446099351,35422018535405177445273,2456349909554476281368231156634,1372183347169617019539012920670468958886811,20122418460279638833043662345477020,20122180774582727408453505613437853,1393964742371940259760529165070888309496734,164844068971183393200176360114198289311,299840317122543610431413152,20122418448189052255118296048081825,20122567011875427259031234740100002,2456330566888990515654408149923,1633520203990965764735055794062602781236132,34978161645170424454053,34977837320018503048102,35418919665189675899815,2159214072700399679998520630184,304684285785520993182587817,20122002507590292728716257700223914,25962128096456822802554303413787563,299844891104318197011880876,24015373293982250628097305347365805,3763492480381300654498920668078,24339485793635942417332294083845040,25962752094399687247816815367068593,20121338872583297283345928731892658,164834008044185443874938077931064400819,473935521791129020832947124,479980150889202166706478005,470308744332285133308828598,484815854167660683405302712,493278334904971884795141049,484815854167669480572197818,470308744332293930475723707,475144447610752447174548412,3892383315565406046970293689277,1350320193898254394585547051784330757774270,20121338877419590929672398174297023,164834008083821284321083779756828564416,20121338877421362069419418204773313,164834413870685619757751756731784272834,1851300910057949461748942780473083949620164,164834008044202366770377333288558959557,49819542475002174894957457242577862299950735034679482966088646,742348935636694321888226745565275850341997263601966023,164834007925348034626426594110577187785,960893487205631045988053701799825877991315332362181579,164834007885708565041530676589602577356,2416734624242149630103517404110,2270528794866962568338493059174872873081807,252573928623278292400632431446867745745,2387020427666071276000809065426,5709551623295813058546935834961247533507156948,85080895838114635157125880259350731734,2080011867345974132076659447647800379874264,5149929093304879805820560701260178849876052896576082944263136507501538,4090275999424091673941211454435,424369563186929224669993956,696970071039894946382862043457019874253797,11285527438509498233835089965977350471379852262,3451289535868856569647366170521248830861666543181305653870014839561192,3169280048465509030704834190314,10304424798714567733427097402383344,64283799614467685729418845401429433801907799205630316550986739,299846662153940440688139252,20771643718762737723741567147088886,20122567071118990886444800901520375,1897368297006088382506300774182038844493345755940412378982160800863265126257433599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 129789438120819203664732653615226409199201735501735964402496181895324069704228269658700145620035509208956720302179415500029075133257641492614285847830530509379676559732723611456567700762697263580367619122913969338480865568518625081307727426276524615217103109261251572986129698508738708355121767849610088951861499150570134037551854699243440055898751308847911422736056936785749727530013908918053192458119962749682241965417077675324382819985478537302250543591138122776408827339479154187299562073079863740809028139245659596817579250896049879427140523491965059542521787849239498797846664934078739054504870926998744543047181523391390391681395980864736559486624375909585080754216954904368629979407296885971584409691015231642039310323188397254032738930379924916387439707287777333230045457695481845788022834616372971540542521328832302722221939592260869308707252733163840054236418723916486551339739967333721699479398277766570253793914729146343761388602147583220909606439327882472868519167562435817701809573111153325462582909282445840015456855606026401385460687430056304491587104792398956862974499067299213215356612184197882556089893406094734910723262392987162109081937038826737152818291546938248782086953681204408997436418589426980794127127215122433731014072282348004524753236001845519111410318171972505930281463638619219997816366907881244302756430826840981527843851576751184936462923712540424361573987713639188354322800392946098697333627464549212120717550439660688833840380454936785222845398870807378249191221148045767778740343152191234476720598357742165738083817609842981308520517339915076892351097605665830982826657787732368147216968637283857448702113210228518093166589116873614180000009324799315460551270887725842344223298484163070906687821546132715251075517920102831179464804966927893207809169175033559651734654475400424926971450436244205328424818210881149551218078572387542550023063765135265544020975808017304465930371175319609316709518331050562354139402256968124813837703687988359469785728255008241287765592933681103314765834268773580562679002392513707481327548708665277962778006491709841450189137268217488270623537984960100292156007370681598538997697029427544971757179318079236266785755096272667873285253180917448945536566487824217369833848214524702216161048187683456452585575852851771671664230846525375657980243189962470892345915674857156787064637230867580859072825137811065201945189769327807874465013619741872775300996144699984567984785275014771844698992172042464437282175642017095821403251555822898808144355458921057756569266434059622905332900996242361302090689014482674755102494275624416420380554997913110078922373470769038966373782543998624262621898576549913760995299739012693130387204077538092331834347498422821770474207517577214212977067264338422569154866597044140758679401190931713348748982369396858182293287860793197038287925464207774636433396255285006748747684991927313274453300667706965164247797778174418615644196261888742065902610514242857862123780119255400969464670611686211204839855895862179434210233739096335047033461025770944115315708435141681167297405914927444367792842746353472201459045610513434334077614737757553034089444896194321126649002356021593786765236551583567018810799748377219600485020568121430369120437656301943250237678345219152904572191880179608454389891218523354356901791885191555076970855974637112292344894882922891691284578329603426976988776109872225216488)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3451292826878388149622519759660394359827383349097742554636390119676988,6277844108074707740361707782929702229343558027346413788225,11062422007134537303770974403253680968519556170,1393965407391883513973995956186933385796689,309522350427393520863943769,164834332741043577488221553512040242267,2535592586705766480248910158940,2535592584787070889605378645088,33059411797997385587809,291380788044465580995550306,3783299521305050683868794788971,27387855149654840346479375524960618403034329901055118271054010919125163142,2436561008569273250905637690504,1350320194222772954290964312083643116952713,24339961177118580614623372737944716,36602484024541598981264,170161711715324738592616924752192609425,37339579102378276822162,2525697529314924592618136149139,37783489987423336537237,302267762221753456221330582,309522350283216747520433303,51428099032123959566474427735214287412110021612781269811109016,766338392098963347212122532095909587421347831788510361,2258268626773776076794390748315,1862087913304042560185091038364,421299992171491280474532003237455834480479142850062302389893766302,1257864355311836881521593851039,170161792894517030957143561061386984608,1350361401994602414145081955156525021306018,164842852066229718428332432609404689571,11061850262967798321144946378524573875492002981,696966750890602179998405235261374360329382,4745417992961704886514204692631619803954864582873963086120499913989287,766338392098963347212122532095909587421347831788510376,3070244840157428127490381028522,4179199844252687925574295053307473864926607535745010878261303776156844,189001651337974319211191464403615303910244124369168921743520364940673074472125177099361461,213351479175094277214083173126054517945,85080734004695224087031339010191203516,886064603017340757850860082992992680809422291303210173,1238076662218841188254977268927,3070159005391055660314035788992,1350320194790720051781725121047944432327873,499301269460948690666626242,6081322480735799884908350903472788061313133648666419829975,4238785283842083059779652033752,479160777402877334834305760142925125786844,309522645683327904588471517,23204007592448571512971953095613662,2456291878458515397782695320799,299846663649124513536056544,2416750341606096287780224244962,164843420340162726801588826968784903398,36602484024541598981353,421298987810660768531471495866245900951971266850444845469286702385,36454819997761696734520,298638475717465376837377341,2525689066096335495486969781567,20122596762335202160391060562124102,231611567677886350301069072668890551626855268021837627731676247966632899419469,164844312360098635987203768365344365906,11062117049661431094483126686211358832383532376,28272896438476485359176403504239774098327523983135458769099816633180790108,51428099097976665939774261384347596866917158811727512873115044,11419359168845833832228054755657261268648500648,3451281297096596386510284049714136497978451982247105113734313276906925,309520579377813059704200627,1393956766192847482679684316559761602944438,7356720942533740093104518939540620721225850716763628051896,299847400960540079474613690,51428270755453350136196366444340626653669779045243621127134654,51428270740487205541409390085331785417657488477917923395935709,51428099097976665939774259390424255670049738300154845760232926,23041728536385499426359923345759711,28272896385815317598292246935258244325001298398915833860267010433942986211,1897367392822453519068457033432247580461163244828879392306141066812105878234111478,20122596762335643422748262009576954,51428099032123959566474427735214287372207352907992297632439803,164842284109209361292436712976505314814,37340173584126157692415]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 199882876596460927029683558752977674783080111862337348479140802372210961835714091484244713862804762387023541909259739955567383836246130219575011998049409287814055276984294920290730380795598835819841563071314263218781530673870574117462971678652448141097339163400032418008660602385280213008306095237112121471067060496355235676260057625381645000344136302499217165568748604701510832108429418532224041222601161680020173054181843867594289217063180475694467836922107794975235322390336788996806339034662761237421633925117337194672958337918342516635952511842992491039594695835040693755281377723250142351956609916921432389055854663757664451031817424816185893537989460850951970093113124259641620558451266654277833320363923670175891837108581796492077481732046302880703162748727212362241568041270347190981590275723103463183556571105798423280619843247180296078963379387395030091940748730333350580822184291433645737590292894282679495904323341999395878287695622073777596853034574544956916584370153794355450774779261702360562047038611165838228893077242258851852987930250455543508361843388768759526537537157334526586476814494496391508028979940234858342949509186584577159532318459462200740665780622178488770772204986168316961645889665133805567460554606785152365992289144895077906478469100329090148954905395927797753973646427074814036566763199027621018782332414364810988330208186471083838540448852502455189470671034183576628715621053736793977406829102817962391279669207935126064920003543897116145326825515170726586519322422008042683039334783328262953044355656154057589613732617141473233281607719498255107355193180724585436109038589068647570450624040275778608968382833442382132015489944037609579496410626219981193605606410458362928126350733907855542363641467450788523209250528430449329145739182130509122496036696876894765853156217433013461611700061383700411885582509216266288164957616309149985068306924580123675138718898752140833928729163115759913992121193261608391409908291066982257972749212578665555280534511949238946001283567907970293490512449623872581901620999748550088007569288215648087225121384158946416653662710380676980540081031826766377907439479273287398387905841853020137790904187806134897684373486614030291283752622588597384281995070406285530162948189249224637244293733413235882603422306105106214359673570179154601459132478424133913768267360996700901758496904115482537438714382080591705094686485701096833136113818002983230720644426779059036035928616699374646245634849617971023313451363448579997898247867966844319447751119908104162579409651239510207356411546583724178804735543755795254607447379146788147538830750661276522310907964122149337276175295177092936817396321597731018541472412933224219767249630408011599112922926967304405371933706823497423211303052825339370390673438861872323298383075226345871791880692952358675135481484790777600358932920274753513910452192843298338860600994229189357354613130546023611312508220917241607511056151986397237316111943943993637215250705746309646547215554845370594287405346039400151322447597188266361268941967547976192748244148982261767438559483348807185611721488337467446327549417771576)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51428099097973377338055589617799511195079284281443677920730925,2104892146696956516077186376636505613946230666827900004337248325409395470135107378,299840317194642992893009715,11151722965989167678353349184129759329669357364,3451289535868071916962839147389377427029640180513718944697089952489269,299848139496921534614478648,305894835044734688770662203,1393964742372227525929943729173856081682240,90624119394929729387898592374388315437626812014411,421298987810696683107108821466592266940275429303449020461415833477,170161305829410700430167239464713232265,3451281308145325307728050882341258784984473975335348896122480169492410,37635826024410271981504,192266808963000764514249794248281079509685384013973656624433054090209117850664210751124093360675309156094131105348423782281027583]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12290780857942953031011421409389116622124994061843412851749773688871883405169110971111324124074373503120295666413432448620310820978294924301767929921544136767223739574714611438529560448881641249944135831611856405548631449672811111704768772759134287407407439493807252486259845799284421474157878558649887067490529128848201487932259839394898756406235123542679413756474679168063277553130301118594001335697048797602299985446164482819839098603330144944958698057625245741176672571376771359966083970144464570839234684077846232513249578225465479962155899057808536314459290504346757638948590148220468618831226453736149833435917820926352259955935595407402371590154394043717210117591534870009883271220060101382114551207288770475316800651828126582082875400078629780083636809585483731593483807582506930083851430073712073140321948539963165336540876176491016170702791963703101203854365713446309445099499599886414422910765484616488654258593425765258525187024680469373030380581766608944081567487960685288811738552219503495912307715721065026854969638761220719914706321425089538542116144607523301612310703428842708106206445642987419628983162411065426586351438177194270387116180770472678354691239150952398886114120388759806361996538808628765521393273796147252582883605246751384120153017995106572844011202116315993213589812424732242317219182102356557240804583082982264649819198273217614107606255927540229363566766905648903259076176420900248226738642134598902631697616739976159378189955182558592381557860798537388293698655859238722379170423571600735230317071837131837190274947953328195873712518131583349967658631876624388549168825327589608841176114172126318682610315275877475991372836086961004069287154353068142135122351003403052185122634323789770191120218136764248481420395363611499846900271434957798471257023258326520227517515996839891358159797063099885548035728723614059416885548414485083372572186975050264594120957456211882594447809566318021301253591542286647366891360367555614741737027406126107880467037987896722542755327797676247842388065541619364647659300569459443077907624728203464187732676290676944988060404970775921105132733007815279100545687428974306773317761005098616404028667567089238636857415803015261695013162361637569788953009100331066185855011485445412101076745613876001379854439967925377625914014965855505465908488444506222080030722517004030548891200798731965088132619494080862696406435836497926736604946463763713225669727419421325655980594746919051410291278645165746165685638957575262424831030603593373497389017363415094115907973107318500534229384188542285398568749459653895484697746845185323093475418022726469903874830424866604870442360227216707391352471445305786268930407887365330316269789884829169158089733421254977665124485313723618423311159700811646001974435736342551122022460985136600580405)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6277844128170578288336863967016541893929711987985986003250,253907698650631608804507435111357587764,2104892146696956516077186376636505613946230650212144389006133184984169877197726009,510156230914296203067747594716908705892905336820474229538373181754,1017763438783608545559186955814230243539256368282640700,36602556090932803674429,1393964742371643152941289212248191961276737,2416730997464690779610332045634,299840317122543610431414596,20771693319792145966167121294958921,170161711715358594713780236138118390101,20122418497756781962926357886017878,309522350283216752083870039,110354525014776092593427474556013909635699277799769,299849172856894013373292891,305894834972659502546690397,309522645683385090199986528,51428221706615114286644031027101342555106375182041733093826915,2456355960382347038982548496740,2971186667128732985179490132325,170161711715356176271845196506565321065,20121338872584773329230963862675819,34805427035030336991898036299473260,2456349909554530397131527037294,374791651146524891262198127,20121338877419590929718586521035122,37635826024410271981939,11062481904145764063818822319675926732399714684,164844069496136468304410794441427394944,3070233958939589835101693485442,6277844108074707740361707782929702228604697457086847426951,299840464858568597325193609,43204778195978277726919076989583008140,421300393906053228863106201443979017865192257749394464896124232124,2347389425580291850014549254596,6081316494424691925994165470871585418236339044224385130962,353934872533978293233682728428650461962707,20122567011875427258991652321501652,32174923050122514112984,5274020775876254605336801121706457,20771713103859051582579305629983202,6130718568842493697514734814200913228992728987702633341424,220050179884031031414596083,1393964742371870933908517469977611849474548,169496691999937333171888702236424282613,2456368043589344499583877390838,766338393883251661426222966462668290935314895332975101,1350397299832419725703918606743484531220991]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 49194776230800096461345568237749197121625327167322306953719389887837273379262439261788947832924473915237407649059315917627655082039434167785508643957974044650812985548292062596563830303723984662380373143963345836944328611718514059754469478631703532846335215204864888871329210859157474345734541073818145699187126782399824115605153841914561076499570944808273661047006064339809238940354672381534645176432339657960946651389108515672806240510733218587727715996614142824681024255843351928404374923343528761811861334496514959414337722084291032499750289752357821249293076584444494419134812402672506081635025720332950253983822364852107167372129064933609311192360002091734276570748994519276295061110490045137356720253007779027195064003383930915603525499922698610814949090232188555897324356372535384537569184146820117546415362866244505707900955370264402675141262458021636208858182441078756548103150858062137113419549622329064926885001062869389535179901636698031295365383494587741202848504265242640784728909196319431930931078702243144736239835378354696738940914849863225585016535483398120116453409794395966586441269003059810581666225111739375464418013037113937183631696483730793958428608749322458181291364312076576844850631131077064673028752890080610023740861160792420057672256886378237223454653600680648474625448923122880351489197717882210354702226363185366585419525444616663759344821309154035566913637667395178466170680556529182147513748351665969763349698654113505649576696652517045975699497643043016746694424728166161868192646177803670933033314544118185059241607735066685013828081539686769375368427674610193386544923706445026059358912912240133302751448305076381017302409045056011105439049522105752451134226570816050424850474988405232228790826794293748360673768337039734585258716503732865703617001817976436517482690706608332425615050076597037521044724894534315829799584059198938913248540633994237157853558392013110324955073679430640228054352113854535351361649356082250402536502300448473502538302881427043431885553248741329121690568316253134688569493474616935869637672156183458052148270743447074253715777956866117745065811479927616299090567807769230286681759782960355582268404249706601185291211568683868329120664750314973665774631198672821129163321352530047323321191824755531401713052675995995292780805806450468985298069379747314308799955402545763595302515722415594523320657310606231148311674966129251154357443016745271824659198136009526459662415808749809912262029296536588227010145838827864704783183772958369473030782963940659787916198912663407405300914838912417237592197850605917622599581966676879748099775409139672042145908960924480661864763964699818751655217014101672322830159043120330467877334688384825999466401686124057100457916127124840177745834062117799890600437198121290580211337170888629320918468620490364259753227763387040975631309261778355503748513940246189779290317617587545404479826644534922067818531555445516553574168243163109285683419706016)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11061823028414500000444801448451442342586196583,164844068961279872885803234927341609744,71786506509666696506645644770544821024,304685909206868140266398575,6277844115017063552358737703153635197543546392860649497459,299849172856918228938269557,1393965406985868826366453921881141989647222,6277844118671665101229451667384024068170526114941332530122,6277844115017063552358737703153635197543186058710971491304,231612340943165526212695381291502967065391715565004603705724073219221761041396,24339961226686310160317237393925109,60467125495169857537118115020651752386650285692348982348391423]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 41371761491697339492772401072118309882411846762316189095021707198013625668733206332627210898641606645674552869024917906411840251544336830763279971337025059943052454276941293945833546534514124553228729035438958529025896015024066579623812335883517514512432286457428945527857910404965862455283562549197574561135707311899825866085486051603294951800413363323386008453780377589834311330563241229572067038406310027120793918662812566479373972057623280622806791834387780799891251242376718814144325693246927984985756096903750716822158670645635953961448864114884890368773526028260191122151879853952239423736231858995357212475926388148870657535034943636495794093302896034038853944183828496195485778588708478527625644036958267650639129756342484154570881770860594652994715463852371725727128177915976239829453051730671203300583642640267975095128213044380327315045687716409770506563603585568370979990935604969679962604450682865935443967826014144594359855325023108105100664280950610704637944852529622880865210907949457461464747972946394001846597557744533415070572233964030698858497166037099218650916451524910790310862778216728820385869665327415661004935896688691804510250794148498487831825940001821378586440284638360542515515144785600952026327724177740554973268424066719891110189464541473599145890956378955067736077060844263679182677492092869954066479799688049382170793354195141639858423742192570312292965674178984662031863760921131459932377428679340107606713376734004530489630244974769493806210137189007977999033596995955167455944070214169718711946378981738882293896031582554356838748679244482196470623458050149363816846751460589392821127425123677609224981383213616773923612275123160529992111940807034363456975164559369958660258375544146887562755644953974884124876167972393119270474145045957861919922506484321191193304268815625274065627828808746092744512562938965050230243610804837998782127020569699563512204562524626696479999311581484649262940898644741138207153032089937513242096966996471406505722144844728261303022747980844105817009137753688677945611130429110724153525984854081355319311509547388574461235241738609966659221249793394548892696932836426953611210340162121564456728252594405476901662732509255931720588299200768028573593609823620660462226824950959594472276076672182359032206929702403023993043029462584548077513965643297422416495483788312517695936528833323045247481067284097921150812988439556568741122727758636462894001872675199709866544673883805863617651215043247344591296274333278938779250067797498252431688717637564545083590395249427530778867485814835155922435457846904494300571648263181334432011450453291436519945676423286785513892521378422853105097240135605739678422148823414864938221484587278486920627413778960380122031418376391835662548281422501450120930411914084374028800552357349936)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766338392946418890668791223529496484075095953626801377,20122260031760346877307739723670758,15416493386689754228425211498800362,164834008083834589146846229502397850859,2456355959792105282818782536943,275667556979220712499291376,164844069387189281776300272668378932469,1350403946783714837840839614503386565321974,16949916676395949994989298421843591132382930172,459410703171459715525682432,299847992121050355748840705,20121388415577328496909780401661187,2456268905473381511297288774916,26861594224124881773830,68302468801237255654344166876990786219262488191796903374628107,1350320194141653232695002998740405637489937,299845039777292048387548434,206050461299613254390966831563800257812,232139881090491981160162594,299839726466388104783996198,299839726898733669011563815,299839727006820060068455720,308312686647798784352331049,308312686647930725747664170,305894834972672670379287851,308312686647921929654641964,20771693324620026978230729033786670,108162540494427092848558115080481933070728460117298,20122378823224215687069120108963124,299847252287594820502070581,164844069446610395396848264566447547702,20771693327046881493408621830612279,20771693324628439666455395832440122,299848582218594576560956732,164844069377282132913400631768246658367,20771693319790375024679627055867200,304685907207250112625550657,307103758846479370974963010,299848582416968466594014533,28272923437921690594096133357189576681601205997043710607229135493360690503,20771693324628439270138628623836488,20122448220411558377188071065527625,170161873974610034418283815519334704458,299847992121149311795340620,170161711735168055408279401162027312463,20122448220411557800687736343504256,33832029830380085592453927398385026,20122487834492520361522073603679620,6277865080623426473493825064593224922742152530348905244049,295011108070923909943043474,166173622059984180218889651375667160468,499305107032317927720134040,299844891194440768168043929,11062509132051786303400085088603263813587576222,51428099011171872093698603500170780195485334232439388300551588,6081487106838168935352990981250782500981299131943467394483,24015393155425721848620113070269876,299840317068515815852877237,898040153366423397154395132391226747667004424853792182,51428098933348005809043105503271595558248488903204440715994556,231612340943130959166111245146482636839028132275959095621266552070244542621150,3343408606965810114770030465814609037541603333834096829166903393953255,3451292827280294357074605162244150974761251533848297130966044466652658,33352689640518882560006490217107559795783446640808858327760678641705395711]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6966744158713681494966424025660806631597675997259318864636300160117113427232582665060262051620715305093066249604334473275376572296578125696021972164558259057876465435936315183180939726517685405797413624881236651370623037345764216112683079938449008667577278857697111963488669863930805613368095872415128018517923300681883785289164793275910708000638991686697307802937236724159321937801216016412868667450904448096303613621243782847179301941030393617104761722959778943381449137127543954115109498192470648633917597148744847755602988296399414397607187480750009457395556071759734594577257675230386930660328406449050468650530965328019730958462213858003187154882770791291179466898839576789852439655002450438679442572840614285431774549576937390974463259516113669419170305123145080197165147114423587327385996584133894012086219657413647025935506844560981301373637407952939183813290889050781713633773248181605368479518289954827290181341866372732359733887184614159594848629365511227384003071652094319824396793629952692532103692161500387967221620208200609063807845633585186846511797460572436456342399491327358129556710208628941405511854799884472313825395411526754094647643230092769697328711783204435434209447227846296599058451453257332815929442373234943697884521514646048879009912803608095914749119095203212618447584692090130927857391452842363594227349211213562704938036415378542462822445072756525787975066824834106132446785078023279479960791873064091278730921725938982687139868098699699681297819896419761086608428061572489483602722032908221659592696620771214687902338833847088595609469219354502267932558055823307069983831559102873369831692820506347476475141078421989035465711054163219291030156146657520307383787103828340520600832188339860371217943139952989339596172995743676902803436568356648352122879066666117963878920418570780205561749330265197780839132376502174726788870554091971874704606858757585142583500482434148546098105350309481821164916333601746904839967041660440474460324638237843468413250310829530746532673926912843263205223785728318997545736365519679628462032428373994595240535990606225884316705214499497306862963082355841965809060827752983958114472795685775158626817571943149505249060837837506039497732245873990725253960427594376303031265902904459180847282113030733911667041705323431855915420556103439810812009667421936356374679959549161163311015672643376818455429313169618426914496781298615380223891759665220229788979791641413776581969999791393940249164603087994885040533370908938260556535243964317192536582374983373361124588473970211284154412947903141390482350484836064360478044790874204338303476411585235458913381452259488115705647212718814865672064222858460813724328160137985727407137599860543228042226236979254900965058319725138240386505470924389268129555632498827731079956353748774645372915794045717566374733357919375946449595867728509374485180858747128524159089270629584810720840768673404406020985698304923259749882371759268701039942102684031499564743921242351075665340719133230762607781713711998509206167924959250706905973811883702894595311236556864960086723082882286131042650932441005587526992378221387812030647421)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3451281297096596386510283915762666649626487052298468444956216263616109,28272963877831245143759578295279828387118746928753400778320196139731560129,5709671412661667801437751461716731398862972613,2535607095290999026745465120454,25962128096456232308585561372665544,4248712981639218249496684766922,200733549237252685483094919527120709325,20122428413371962954980349636781793,3343341132639877832016584339202935281626655697635909569896936490673903,164843258080896777920692012650096633591,23041728536384761556603573106812665,20122567011874984230893506677581568,20122418496551841216490193859127041,6277844108074707740361707782929696183975599383940973897580,6277844108074707740361707782929691340155627394815889254275,3451291181372629238168881302358559982108445896506739524894317481863167]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 28896191088751962247997324688782546803653312314587760428129795698900129763369878365341851798760563066152619025857053557251092456362213315574372268281145626710386931683798711805362140238212936500194784397468477707259389799194732402978866079421492938937360988415019673093392023919572674232164429785067653546815980891304829276419465526502006750645384970183757410368246555025407422280636514765354571458768571453495063631254305875237570897670230692904229189566736246348950166270117640458751467471381167280655051179431415460899754983650496432326308603431648281798916639725889579761107924806349245449240668742505730004422680382964423250711316366933139717874268580833688972378197666159457733198673586544131223476331877952252976542839166104036202688186892862224592923781035879646369993884537302956709244534001705338530881841871407775849245385656802402122035658567039989126645713588228837666087756789903285602946171620609985662633457266025971973681374113947349999777161173676721242982533697545715362640195373637425515115041301467068150256027975194870791855105108994210352514221946565497725547195562193750890281467744264289005709926933794660233402438053551177711932060306727161758134523347058670755852392314519324993210929629916615042399715466593186628395250561928722537234307422319091773463184580724011427115769354476497922241839607997507766455046556012764872742893056606178161528032725677150867447645797149869813036948535106943085072680863974242776134839684038029336601211165563270653070690349813120474815312698377300075077990364268610723472448472097849785523688742588915762392076556968938357018551155101855236715552968260979858714284220887829057349630490948406437068291690359656408113827609003141644630885451520636032831551261756425643138276990964653671255221519777975386908110603923248907441083976876913484368945930620909681458072197128994200689097522340901424394198746766895828448785451096459213319843560027414460363549688082216555403308587383448917194940616631807511930902689111123208325812400085780041144693787339779524133380976255577423358863449302680057980883760243609968034198478716389588630194358355637683250903594643368669823803635959196767765806968002407566453162482636203892309289867069822090730293939392154915615536470865626818400695865598221457845065259860394490419036472531677704502792471842776511316815484551214068251846020892302791876493728369016081843228022404283593736125377207514367462743240549530822385073420959328395055123544648090639541977586906679489201565493871995106141094967331912693301813336969964739957849348480238196441590063703499448725577748322772492117704464755934130777987618190367835774803359089310287041145926805950373055194705964126138052758195449188975459872696379570396408640916985211599332192257715068427012949317814186943697893026599691301968834819482284608064212)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [299847252287445269740693511,2456299133784500616635266508823,766338392098963347212122502341819198372557378733123609,6277844108074707740361708999874295372666397498730370476058,6277844119766943873684172187315600015422035841109193566235,4071373245726208595858306959380044371905598544805345380987489594812446,421298986461986863587681142060207373562446671424817067954461911327,1350320194222663998638118001044790106532128,170161305462973187572228858915344230691,33208084954391314737446,20122487834492076756864206724933927,51428098933348005809043108161727587128080234674798563035097385,1238070617589743128306196064554,7295932555705428268,37045530082090306775341,36602790271495419210030,299841793258450047691663663,299848877672757726864222512,2069081625536614989613714162577738253347122,6277844108074707740361707539184182873806166109283511347507,51428098933348005809043108160997043982084878633408165468416308,51428098933348005809043108160996826096175040695091640947812662,51428098933348005809043108161565278303430141454726968147618103,766338392098963347212122502341819198372557379538430264,6277844108074707740361707539184182873067990053178735110457,31585842564210716487687953109695382096523519066642110059229483043893225786,4179213032394811155036975019630097641873540071161274713673176808597820,4179213032394811155036975019630097644631947777257901891330002983495998,4314012765730564354010310095065201115561698448431601624931958831098175,28272896385815317598292245837883163703346609310119040124288702774967478594,150207160599791167938148541614602024136667379759994870987329222225703740320190625957521731,15543189163554993584706363049484839164786012436691748814082207755920750231872168831302,679644810272591443415811315504347323836168506059401036476365842759,5783329859090274222819662417307765667117209441131504313496662763481416,31364986681113418446490040922102517282044921320260665507544922513971128649,6277844108074707740361707539184182873806166085094255536458,20771693324625634896649670362671437,2505890480716464216506864773455,51428098933348005809043108161646407905572103445388049679034719,51428098933348005809043108163593598522177131202926108709136736,2456349913391939515839476672872,170161711735168053193985549780358015338,1350392643720836328184971299336094228425067,90624074809768233397483214861811551594182436727148,2456349913391939553222872017262,20771693324626225877020382942996949,6277844121593820920347800835070244750060310814420011756014,421298987246639548114704290271147723295684830335092809812830759407,231612120087246217367971624295710449385004146809435313374681683699720413555199]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3806842389683903571428348758767454164451591540793049961433140077380053303561445101443061658173631963274275443751576396051865320987602094827397722890957134235248917157409218441986092850240302555470143395428846261474139764873052283119767132693582389435970209355016893579765782244590001180191759211894672297529770373372776891068429053905498063089646414350074753767145959149028480406086648702142075173051895956129752067998539769229166415906924831763964108015322451483374518580482528460264755492214290650554317178408972298073754158700214194039029498388057725721450863551077106227058363209299406876260707505401776063183058938895109900199076274716571053439643957260361384966220190490778492036608289370323524193421095046323518606057125109036859873326752378895319806342227761519271475822462738916758748244601304765938181034266217109961448450296186428690698797506272968897857744733227556858287787266829190912498508684713973973542388666562682708553835920175015054738456127477409208406381124438819033498545309987933343981150117262463826496391069113955568862011506345450334396670611593011363329738529310020358203739396714762905518290517600923587413236933052599274463627556611612977123323134876380517600106698907468839006376138072537716118960188329374772126989989944308901667678909576800809878864548238779723788819894144077641835962376610517378009619529256658727321242358241486577807825017812480153183989594024414125454699684525877974736021322056051283775571330553079930059929875449820806189175374588857928057685342240193999808909706486361670341448233213610339282876043090835342825497540101946294322162597896848063113709369078706048115879396293237404746812530186341021163651247293417722548268977196239096502941148122635643619821300061223788771665346369955673897221288190250973072108137830119823123642856120922598046128714443924887568515752360104327373033968011628332637237935339468571691933007277877343882911073777139499042283598367391544025238152508917838130189798192327847695864579576829312463853076920535984246472348478015690071048500534807120995142598228779363726887274366633973569769498700791151234334788357199879196202719861058749358921470516846490669090493116644964171604869146201155553712444235140413953763109762505060601555943479881436916648714151683148657664302113013445517411486565110970581113791131944609924748453479950642032250341349935919274710345150810372740429761210304373621352952635602563749179473154655718067292926488428892179686224307800527226093374566698609361742060635806641422244487578035652892618408066193681547312257199242403723134636612823743946483116225898512469961125751657202054745511320058697214062986167890868426323652287440390528417261655348564961012050731852979417190853249167068390451436758513997002255160665436832798485085582962097298529658660443903543512936547318047573392283001890415607729887043815886258128523515835648726651582861519215662359485747761400778974141955778802681947600853743177985623807324668130364590124278095627784524865742565120583155191648340587342607710436602518179905745398975705866344004)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [766338392098963347212122502380512941293756120440941141,766338392098963347212122502347871944164161132723874690,766338392098963347212122502341819198372563978755681159,3451281306135745500076516743656914597826453869839525380785516600798199,855660694270290810134556713738630456968230620913543925087306754030509565350954956060453502892662602214399]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5120275207055557650538533342228358223831536970325537549526212457442398508667759804226695444049151214176046756412025801281511364093665916992302606824894466776635181047322107315804966213842287859893442568085496484718447086460769853311926715565899781505378700745501106648771426637397347672252189042446675494768279235371237816848407682996092434243676849410846512833616495593345467280886254247846564573474745386744934621052898730086038765047412802003069877492642113287538032693316195866397908138057302780845972493930423917552061204332183333411683113373874069083200215366053946339058586906438054913585462466954704786398479955929144156054783653008335831638776777842139276131991026834693175267205265897803522542273305840131734381067455369732803375044738093981073022882432021258692974503553822321325727123750673746581354856106246237088679218157301493409457051800608347754042730985897208261148054667191384076951986982511296867098134607049853159083801518067635021625752603304817970192969277175167124931395552540320331860494221707395265711766571187506293789788831325184987280297953941345573171671228017359194152002836907497799435191728583802950351931813121297502462120492720462120688123960152614441613620990654665367015766036008327946944049526001601581991923904309648012646330484462297324338677620772444429538117397983194091535516141411041726813546966803002454003571150435752984058800803682139516225244923582476815885818200451325578388347583914265675440096467381554631745865983758627886706875470034598789406612235948640281494649175065669378335656557711721583920855558324091276081028210198891170307850673479438387299496514802570479133187988868006938322709838585120477826496806615392354536769290698341462149689920465919648582911314355836023072046734056098608818683649830213384788998335849691067712078996375879083549231815939623982586259392079227503167462757279408270741079764500708708878957656552893363466315788029813223302372120120651929378663341774269113883280024006146642732225388782496492614466501246631286315196323532650362149844445369742975243399186091559434820183740769186510708022546949131747124900344344341785624896964663868131866822888711639500216545108317492627709171029692326052301458485303252184387452138952146861194262669508333155311821874527738586864026989583269667744407791307915649386519789644796937723355751998962255691766607672079749724739012557926711068357424245374626080954657866058071144642975591330692737606214794573587876480483451962691800935905337709863297321739787268865584996291928144538893505850476090205269297801292708313391394683393081019577034441956752962769543548381254814768128781718784831148331776327566669439266023743936263423212109241121519160782604476683563974740055615096718128899338843642732696733750243653303602337415549)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93547167004267986720229797649147851363837570624594]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 83 s14 11264 (Replay.Compact.unpack 83 11264 727664291690272700033120544788050433010180236118052498107417933639498348765674565982457186387696056694885591666453695757434072295838329058577214318788736248993405265321360352632653854237757189986558713829478827910419297238965261300559506046494138860910398106930558397242148307719378193338915647654194732916117809456285558271504683832665723050812850610247474451134396892650772805578998193733341718503514545947645392559116764038369536799076970530576)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818426765306832148716512139128470045557398834898792584577024 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))) 11346
  rw [show get s15 11346 = 116244402085899461818426765306832148716512139128470045557398834898792584577024 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461818426765306832148716512139128470045557398834898792584577024 : Nat).testBit i → i=29 ∨ i=41 ∨ i=58 ∨ i=65 ∨ i=120 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818426765306832148716512139128470045557398834898792584577024 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818426765306832148716512139128470045557398834898792584577024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818426765306832148716512139128470045557398834898792584577024 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=58 ∨ i.val=65 ∨ i.val=120 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
