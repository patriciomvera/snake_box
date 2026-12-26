import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 37935634227203) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41233498071043)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980976582794) (.fork (leaf 7527046286980775231620) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 1187857) (leaf 44532435656719)))) (.fork (.fork (.fork (leaf 26939175837705) (leaf 44533509398541)) (.fork (leaf 114910844559503) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 84023517546408279781031942)))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 118207768879251)) (.fork (leaf 118208171548823) (leaf 118208171532435))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 101715094462613) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007063) (leaf 88520954912905)) (.fork (leaf 119307817394325) (leaf 119309428007061)))) (.fork (.fork (.fork (leaf 119307817394313) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17044376608787) (.fork (leaf 50029859676187) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947)))) (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)) (.fork (leaf 51129237069845) (leaf 51129505521685))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 86441664369572614550798358) (leaf 88521357615255))) (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 105014166282391)))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 23642117529603) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 95119098552483) (leaf 125905424130211)))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (.fork (leaf 8412526040113556504708) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (leaf 127004935774371))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 8486322024707295297670)) (.fork (leaf 97318121824421) (leaf 128104984289447))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 101716705222821) (leaf 97318121808009)))) (.fork (.fork (.fork (leaf 128104984289445) (leaf 101716168319113)) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (.fork (leaf 128105521225897) (leaf 128104984289417)) (.fork (leaf 128105521160329) (leaf 6789194545579406164104))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 58827026571307) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (leaf 26941055082509))) (.fork (.fork (leaf 59926672416805) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147))) (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 103915460059277) (leaf 130304812884139))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 97318524510351))) (.fork (.fork (leaf 131403519221931) (leaf 105015240155303)) (.fork (leaf 97318524477583) (leaf 131403519221927))))) (.fork (.fork (.fork (.fork (leaf 131404458762415) (leaf 131403519221903)) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (.fork (leaf 131403384971431) (leaf 131403384971407)) (.fork (leaf 131404458746023) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 62125695688749))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 62126769446959) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62126769446929) (leaf 91882494582086001678942224)))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 8855301943827497320592)) (.fork (leaf 1466419) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 6863008549520194945170)))) (.fork (.fork (.fork (leaf 31339638579237) (leaf 31339638579221)) (.fork (leaf 31339638464533) (leaf 93089501971846011145191444))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 136901614182553) (leaf 9150449853405433594008)))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (leaf 68723570810909)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 105015911243935))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (leaf 9371810785588751548590))) (.fork (.fork (leaf 9371810785588751548574) (leaf 35738356228145)) (.fork (leaf 35738356162593) (leaf 35737953509409)))) (.fork (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 55531042086981) (leaf 97926090784102505085681668))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 5839069255) (leaf 4899528711))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6912925767) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 114912455614661) (leaf 128106595147973))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 7181279307)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 1712209) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855446076609906933904))) (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 8043744303020015894674) (leaf 51133264076821))) (.fork (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 119311441748167) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 104576584825608357357961242))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 53332555816989) (leaf 68725718605909)) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 68725987057693))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (leaf 123709890928845))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 123710025195735) (leaf 140202833862875))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 9371954918371161129118) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332690018337) (leaf 53332689952801))))) (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 141302345490649)) (.fork (leaf 141302345474265) (leaf 141302345474257)))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 141302345441441)) (.fork (leaf 8302034753247350751392) (leaf 1859683))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 133606166798563) (leaf 133606435234019))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 65428391780423)) (.fork (leaf 128108608643271) (leaf 131407277777095)))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 67627280851019) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 138004481532075))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (leaf 68726792478821)))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 68726792429645) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 130307900350637) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574823))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324327)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (.fork (leaf 62129856716849) (leaf 62129722695761)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (leaf 141303419363537))) (.fork (.fork (leaf 141303419347177) (leaf 141303419347153)) (.fork (leaf 141303419347121) (leaf 8892402629997261095088))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291)))) (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 134706483732693) (leaf 2023543))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956300009) (.fork (leaf 141303956299993) (leaf 141303956283625))) (.fork (.fork (leaf 141303956283609) (leaf 141303956185305)) (.fork (leaf 9187586568371679461560) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696219) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))) (.fork (.fork (leaf 141304358887647) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073)))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358904033)) (.fork (leaf 141303956250849) (leaf 9482770506747171700928)))) (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482761497348356702400) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178761) (leaf 3211529))) (.fork (.fork (leaf 3178765) (leaf 3244301)) (.fork (leaf 3211543) (leaf 3277079))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077)))) (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3178789) (leaf 3326247))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457327) (leaf 3211569)) (.fork (leaf 3309873) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (.fork (leaf 3522869) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3506497) (leaf 3522881))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3178841))) (.fork (.fork (leaf 3227993) (leaf 3342681)) (.fork (leaf 3359067) (leaf 3211615)))) (.fork (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3408225))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3228009)) (.fork (leaf 3309929) (leaf 3457387))) (.fork (.fork (leaf 3244397) (leaf 3309933)) (.fork (leaf 3211631) (leaf 3244399)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3408241) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3539327))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 11275395112) (leaf 11678048302)) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (.fork (leaf 12483354682) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107233392))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046757502))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 15301959780) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 102264245534736))) (.fork (.fork (leaf 123154966773776) (leaf 131951059927056)) (.fork (leaf 100065759117336) (leaf 102264782405656))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 139648178307096)) (.fork (leaf 92369580261406) (leaf 100066161770526))) (.fork (.fork (leaf 139648580960286) (leaf 100066832859176)) (.fork (leaf 102265856147496) (leaf 123156577386536)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 100067101294636)) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 138550008840236) (leaf 100067235512366)) (.fork (leaf 131953073193006) (leaf 102266795671606))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (leaf 123157516910646))) (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (.fork (leaf 139650191573046) (leaf 116560715481146)) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 16912449615))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 15, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [5, 3, 23] (by decide)),(m.upC 7 0 [5, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [15, 9, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 6] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 27] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [23, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [23, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [24, 27, 17] (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩,⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.upC 31 0 [30, 27, 23] (by decide))⟩,⟨(m.upC 31 0 [30, 23, 15] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [46, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 60, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [57, 63, 51] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 1 (by decide))⟩,⟨(m.bitC 23 4 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 43 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 2 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 26 0 (by decide))⟩,⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,81367350284299,151736094461964,81369497767949,151738241945614,151742536912911,327691245096976,362875617185809,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,332092513292315,340888606314524,393665164447773,464033908625438,393666775060511,464035519238176,94568470122529,367281180872738,376077273894947,393669459939364,499222576205861,376077810765862,499224186818599,23356280872,19596021801,27651706922,27649085483,57720213549,62015180846,62015639599,57718050864,62013018161,195732667797555,230919187501108,230921334984757,459649822396470,512426380529719,442056560644152,477244156055609,512428528144442,459649820430395,512430675628092,512426378563645,28725121086,398961164933269543421546560,58794086465,63089053762,55033827395,63089512516,63086891077,34536232497912903700551,239715280654408,178141553659977,169343313154122,239718501879883,459650896138316,521224621297741,459650894303310,486039175204943,521223547293776,450852653797457,521227842523218,486039173369939,521223545458772,21745864790,25503961176,29798928474,32174977212080062009435,208931102888028,195736424386653,477245766996062,543217001664607,477245765029984,543216462696545,208932176760930,204533591281763,490441517404260,486042933760101,486042931925094,490440978436199,34536448719079703908456,244119770468457,261713567125610,512434434576491,525629111111788,512434432610413,525628574109806,508035312357487,543222907768944,525628572143729,543220758188146,244120844341363,270509123407988,239722258862197,244120305373302,525630184984695,521231599505528,525629647851641,525629646016634,552017925083259,31947657340,33021399165,31409672318,33021464704,31947067521,31945494659,33020809348,33020285061,33019236486,26577834119,26576785544,22281818249,66311590026,67385331851,65774129292,65773605005,65772556430,67385397391,66311000208,66310475921,66309427346,67384742035,67384217748,67383169173,60941766806,60940718231,56645750936,302267762492004626020765849,274910391472282,266113224183963,266113223659676,266113222611101,274909317206174,274909316681887,274909315633312,257312835670177,257312834621602,257308539654307,547622564827300,547622564303013,538822176313510,279308438048935,266113761120424,266113760596137,279307900653738,279307900129451,560817778692268,547623101763757,547623101239470,560817241297071,560817240772784,279309511921841,274910928015538,274910927491251,279308974002356,560818315169973,560818314645686,560818313597111,552017925607608,552013630640313,25962752060549764190503218990452923,3723878398533908715133967536317,33945864616760112255168,295012731564574974149791938,251482546378130106297258180,311907879299243541086212294,23909610725211147210951,2416152777,4026765515,6174249164,10469216461,36780085455,38390698193,40538181843,44833149141,3490025687,7248122073,37853958363,38390829277,41612054751,45907022049,116561923903714,116561923379427,411265404080356,411265403556069,391704363136410020340699366,391706724319651455163306215,31289353326164871090408,394124871286943072905269481,33945864629959086248170,200133935993067,472847183614188,481643276636397,468448598135022,481643813507311,472846644646128,226526510551281,235322603573490,508035851194611,516831944216820,503637265715445,516832481087734,508035312226551,516831405248760,2525699939344351588937154498809,220050179073383096072573178,25962752079892577304348280902127868,25962752079892577376412468519670013,25962752079897299832976133247766782,2357267556681259372349974155519,2525699946428766109927489310979,37635807919851809476871,93181881081063554290827707446968378520659747344650,2079954478262363281442927644939,2079965361398734984301899256076,111947714829,110876397840,20203726429766389912307142815322390,114094936343,4209126706414113260082641113368,461828554846805744978694426,461828554846755158853521692,473913975381508598435877149,494455678061052546466844959,2297839181240535331792960917792,2367220645020199975997378335009,295012731600610359648588067,2060145022143449308805405741348,2476152119350389026210031046950,2139382855178826834701491671335,113021456680,82956423465,116241895722,116243075371,301056917940763964056211757,24989077512599129068293972283920686,2416744296976998214624686018864,2060145021258005580073207730481,85080409585215455019622469322819801400,291385511383846930658562362,36750364204313750999356,461828554846805749273661758,295010370147117758516138304,85080409585223917500413821525277937985,278084965896596592349352259,2228553225847193157073919119685,20203726420095426365493659035701577,102823137612,2416750342639168027681126224206,102286266703,113023684944,308311653576219430940381523,301057360662582140735721813,102284431702,3773395991840173693419877044567,696981374102783336584288512231770890441048,2466273990020326973536880857434,110337495387,478750269027835068952154461,325206063315004462007980383,484784271504135513069195617,102285480291,3819501137640591717,3773396000105323967912179667302,696981373615926277934134157719443315626343,308308996272128136585089385,2198811231504886504404969623914,113022505323,102285087084,3783299521305122794240196153709,20203548093857361500525246817014130,2466236504464184582819367489908,470287788290532664729211254,36750364151517326020984,470277161668759962972721529,67797605706495997883648211980384342397,102283776383,3773371812585659403319760785792,229719520423821929511358850,83086648552810605844948581005076337028,3723877189608053071708579172742,461828407236833154376339849,3763492480381354750471275680140,10304702164991478401066422056653197,301056475002715806500065680,10304702166201142054406405964435860,102286004630,3773395998924588214412358717847,37192671763905632932249,111950074266,4129922732009881355041239863707,102284038557,114095002014,284125610047548079492993440,3723878399419406515654096589217,2357267556681259363553881133474,1881880445346907620353327534499,101211345316,301049833544228748418879909,1733320387077744279796490441127,297430878405763610013012392,3050428136091370625695795515817,3773381483992360453135567819178,2466258269556876850326140096940,1733320387077744297390018793901,696981374102783336584288512231770889916847,37192671561568915329457,3763492480381408740881655828914,302266581756288516842918323,37192960000856571285942,37488324078818037895611,37193104116044647141824,30830530399284500837764638853992897,2357267558304590876233798455746,3179170265135377921183987667395,308312391481982579375968708,4120019211105230444888229417413,301058836456188620449812935,3773395991840173693417729036744,70456386216624323759461067773664432588,111946928589,372358007887384040822149583,115170382288,461828554846790351815905746,3367340786149004507199608328659,3050356800613450082208637424085,3783298311641415349487571767766,30830530399284500837729454481379799,30830520495764186554687255288386008,1938453072505124126963317885601132298506714,30506011840789780536677421177147868,479948568225676996370371038,30506011848043778176238361639555551,101210690016,479958604479581744309408226,70457359891139638563532955323616924133,696975387951878086046353748768250269405670,631607277945756658586032111525664624611816,116242682345,3773381483992360453135567294954,30506011840789780536677421982454251,696982703574227489305465605738508566008300,30830530399284500837764636974944750,301058836672297609680687599,114097164784,115168154097,37635771961429442105843,195868859424670205243167220,3723877189608053071699988222453,27585315141253940271372237661835767,30830530399284500837703066202313208,3723878398533908688737902825978,459410555597551108461859325,3763492480676610742045980365310,102283252223]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 49906254928076375274222291295108690194181036196908861353243881001977964753356882700507871694048698025159573463438187425101849423969770574961955452304917096686219345825173172027607883177434994318611547721952303756946465902041788320004922389181088468854043784367435113805247852723368353913327250035358177945173435955585285284926362726091691566064880996994232705151091687359821333516271149761224489425572222727617924808537349906401753570327615155768328323964180303667832562460887369189367045431768742022617540584973546400801701809360799537712127632160786743271746306454145234658860449859980573287703092123006174868392561935929142739968043570175784472606923270251204068580482326716291267907543416654457373924285493907914175908514552765824504002794811873969409708220027020518074686811099670080621214265855077395229382333265982185549199486793878100319850446328213272775615753122526599161557989167548551149331844560232946518507843642237656556462224557746764953325739513229949048822530869455224221732421250969062213340741112082097347566103972819472865057962221764610789282574379269025194899185787912153622033321974625278000757208141597379858814359779332975692430383424975361675794988510718936271920336690883473353243741838111830946949729340765371528453682689269481227121402113622091312571978500035793038640925728990582457898444083159547459276151852758954599997244649901080895886355715165456517212636283378157101041291963546664945882633744554351756540676886768843551918501051523538162285541272081925777735679303602251880509358462978485899843689182046747439760976854988573503494303845547957463033537974513989306589375395412309052627281633566620283983542974439128097849226008357110845180525610889782332151830750935575028050569361161557767827268911655043159192980183968609677597160954461320395810943602655478000918405319456217099034564357265599948753233905065466782951145181923093795335626002002417263602170688024915865523033129329137102533376614659438699279338474922245849229511229765671008267448270056200503048183166844413373292094498146828542787046353350676492343542452439956267479235865423648730188546110354918337773561371897100720453527180365034556014024822349123227732451591588544395836651034992709261519238957597647740035030049999030096109017683262343897107654837736005931898328215482952544406690435450004645867980603989447118997255976020035072802773980399335521172374610077112171762681122604434447843899641498874729926602783519626266187245866525952685281591064365374654957713498750726535187900052394413354790375959757436185182710505183305395231564832557613837240940449210170797349214787368765557855242430140614564993162854731400698619567181215043359429624464443408068339117542392998898410513889465692593024029015604839784112442267235855314904358035570395273413620479419098877079352419573767187003156551803007386899759371406981743215074158711779173406543003323965086313748458556163371562827390635132731628825119175355617214701971742111010258735710350465832872811013572572868115694364210918129358319244352137176853860322753755667222792913433715632283340247286945659502612196765878165957653994792558938489999522487407704298896597890170386958020484958953395193113104963852028786504647320738010653037544236258703698452771112378367874518159941779285849130725633473909153152479851977522003737441757285006538560778687521464187923998225780178234890015109494695046696905936153344418172644590803639732574945268669276642154442908687224447283130760676910150318957699490161832478457223266336522808700446017561527043988133066968346392913208764690296614790291616613737351902684271913347597695378971133103373427783532754503740773782514537539602309743140877745492758855987780807314739954445668744901296612781571561156428724109685898608889279616845026220586533097965595040501274900170347732574422703903490450967475462816009728428383269895827620521406351286733100375432163667425549538665431331354055420028450410332590452890573097648559358826829509976998813256688435731042184771015100658228686657709001732162027037202729115262994336847239050433226271398015126275595459450209814851803888660042486112912872589732260634618754516750616621203744816590882138186199384048774614521842642808632868984937709980035860407966206059177425489244044101174131989731165109757968322974303844110283265549743326521140129540719646035569412633423158210653994618796334144839787964203532290)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3773352469772257303686535320064,3773352469772257303688145932801,115169989122,3773381488715303467134850044420,3060318349957280364977865232904,3367345621852282965716307153417,25962752021863695313052498836361739,25962752060549764298616000473764365,3783299521305122734857977958926,102821302799,696982703330828645146361929322973008728595,2416739461273719756106645017108,30911659965154702896478035426972185,301058541308290038167605786,3763492480381408725488492253723,25962752021863695313034906650448421,30506011840789780536712618435154470,25962752096817538850997489246409256,111947452969,3763492480381408776077034000939,67798417171261757632956485501488140847,2812779912781391136855169569328,2476177510334501825987165655601,113020539442,110873252403,461828554846790343225610804,249922448552422044946299815446302036536,29856974723799011120428926998319674,188759219443241657185356673294426509883,372366714822651027402134076,116241764925,67797605706496000835523644320311874117,163514598081719703039442600895734026824,34831632655246777520714,1328621887211119427156409740855590621221454,3050424501049698372594478256720,3733767407458171298338078069329,18824344290380910050531342291866196,297428516934256594264887894,696981374102783355927101626065837685215832,83086648750900355681845256572353122906,301057360662648111433388638,489630011036498777707057761,3723878399124258614864468775524,32470161148251430589030,30992789678531565876407676504609383,454574999821002989960434281,29856974723800339718409370964759146,37192743713720954688111,3783299521304906568672933286512,26043881735241000870702729293337207,696982703574108634964908876707067675546233,696981374102783361978372380764608531010171,114096771709,37487062844420294120064,295011108088938300936131201,2545476756236518946122540257923,33649779844097590301317,35420667275173707649671,26861378024972473799307,20284846164662158320711406885868174,166172485690399667443894345174160052881,307094017812561587560485522,220050178208687569570337427,288967363785980987213877909,3773371812585659403318149386902,4540129834176254616,23909772878986988360345,32321614270791040504475,3763491271455481050852513190557,24339961183164980600127593654915742,696982703574187872805471228394173193687711,34240472037204135482019,270826244341085788651360932,3773395996563116707419159270053,3763492480676610709047746138790,436437274973455094019986087,470287197922664710911759017,459410703171527897864082091,3723878398533872701722326569644,25962752021863695313052498836492973,3773396000105323967916474634926,2466254643221815541284275425967,2515764992124405362167708848817,2377115705658083175946608382642,2377133843235266642089476821683,763345969816072636750460579405561415066382497979503284,301058983453612274676863669,308312538371300049725100726,278084522940498861035819703,2377115705658155273133265457848,2387030109256474003178350383801,2466258271770738340771894334138,2515764992124405432542895477435,2218641246004390518373517824700,165508926833421732786124002043874710205,2278072040624486938961631711934,2387030107042288224993598444225,3763492480381408751883483222723,30108185147923100734148,32173968282603196322501,32174472685761461818054,33945288098829181194951,34535439789602838221512,27451890065298370400969,34535655962384952005322,29517529023204852634315,30107896891158669955788,30108185147923906335437,31584104822205691007694,340930363831959589640278735,442485446296811935570006736,442483380261475680100225745,336094070185633119124132562,319167042423459685991584467,423138205676134613663027924,20203726411630140876307549545763542,272040779628476411782599384,253902021312832249476518617,324003336069786156507730650,1257898213499540007081870234331,1257898213499503969488221246172,3723878398533908715125376586461,3763492480381408787059264885470,3763491271455481050856539722463,3783298311641415378067088446176,35049271596843900279592537636475617,696981374102595161235098419262847787504354,10385831787687244639828752843969257,493256788495342665231176426,493257378863210619048628971,4090301392622498481251604566765,4209143638755366494641562391279,113023030000,475112864947218479671546610,475123491568991181428036340,106580185845,106580710134,484794898125908214825685752,489630601404366731524510458,109799379707,282920816586825336115368700,282920816586825333967885053,282920816586825330209788670,282920816586825338262852351,282920816586825332357272320,282920816586825332894143233,282920816586825340410336002,34536232493508948857603,2317687329479273195238503944964,30255578934535570723589,34682797512225863111430,26861305962983342150409,26861594193359493862156,301056326636048318546350862,295011403236843491831714575,19797969280834683930489893802906385,35420883269812655395603,166173459780896683451945461498086232852,278084522940498869894189845,220046932590541312072815382,11374741344232656209194801026655478849048613656,285340734711818994744169241,2060145022143449308805405610778,2436534410725430145565474788123,19554600181095744058267587171193630,2525695107773648276458404778783,2476144861072528324441068770084,34240472021809630516006,2317670402009041363447322448679,26043881732822558899625518589285160,20447046011897116604632826269274922,34240327906621554660140,3486308759976618438091416277805,17363723544838128667951878656168750,3773396000105323926129932505903,2228560484715800079741590737712,2387034944959824519292576797490,37192960029468036305716,167502525477800362327216208234809529143,155537688445777277236316439441303081785,2347406355559875410397355840316,2416739461273719753907621892927,27156778182317086839617,268409573888093161519682371,2545499734240176183113789084485,2525624985795799388758018593608,162184639830051325739460439622682809161,2129510768264001333967905723210,308313128739168002200245068,2476109802223759500195002422093,169496610900009478621819733398745977678,1388516236492808304884934251011050584085329,308312391481982578569745234,308312981921943310526550867,264782796933714012697236309,229719520423692168885670742,166172485977601756558102564550025909081,308303831273901288814613338,34978161647371867460443,2416739461273719729718365950812,1388516236492808267406315291435916861313887,2238410805652363463629657445216,411048357058066173695497058,166173297343346817027320409715485774691,2099788120866915185882015339364,2278040604716254222065347826533,696981374102783355927101626065837685740390,308312391481967185406956391,2228558066273847025726294823787,2545509405499051036976123712365,277154422952952319775224271699651990385,91546620786,3367337156862788462685952021363,279811905220486822755186768686405522293,253227345304788505297110627480798630774,443691420259010822885675895,102285611896,3050424506805154587783772377977,2387020430027524740010880537466,2416730997464582686614689026939,29856974723800044570495395517993854,24989077562165678022353925388538751,36601709328421623698305,37192005138780329481091,82955899780,3060299007143878265346250642309,32616654085183168975750,95841588103,307100218566825491315856265,37191734672094974874507,26043881727984345999176293940335505,27599608148458812937107,19148892559436573398894741836927892,3050424501049698372588841571222,26043881727981984815934859117728679,4040787420632753455921579234217,1125473186273193690495435806302118689965776031868654509,2228552013379490587304383484846,380168002392596665094567311982422365111180523290694581,2069121502376488532258625379062502541661112,2307797108824745428883355669434,18662045389796671400375771056509883,213351479155282403243602101392794981308,85080896432399607344587011642351162304,275661947511497510402855873,85080734133499023252970383310096602051,45677323562231731524274072920384882694458347557828,158193547932356048453638219116404478919,17039446328262478808135854632444340951551972296,2357267558304572857436169507786,2238421686427551918456736682955,18661936408756235285416537702994892,295012731672674566862410701,2069121502376488532262019579972065099387854,2436538037945628872629344211919,696981374102783328122250460749541778822103,1328615238961551985239942905657546675786712,1285058431381396638246241118079570639786975,297428516934256610371113952,3050356800613450062417428780001,2297893588806168727225953850338,5709682307679990442941291343284903423822795758,1747775317402372344328459111946112991106037,5709682307680071592390374684877676746204812279,680639844067660772995213827211660831626232,144902403789428975968465208993814090745,15173045020098098819350955460072444,36455018197933184127998,285340734711792596531975167]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5556179243531023310147811426143744477669213900380172977939193682903816808527849757760710142928785421774861381860560491862895092009187921830101786532394690013310608424920598284438712287203494305905864484762180239376774626463008382282618649871960151543962039001765387671582047877894736201666547548752815400310839488478435661435869294703117247487851580786285639212764317083351837979055799890010920998535651846886356302592992008521159862041452409481794239764553024727807832461935363440836206712366090346721933487795483147187324952623828278773731581323063590633211541695291188098927137129575399176285222740522452840151939212198759797076154281905077340057360791072882772213198196207244546391704995638029320623248028265990416589741359438277035837395192431229217737709833541073184567477038554854445332881004967626278596611084803037053811290568083750939869800197686580821914930192267176785537106418755993415997152225458694641767861410223152231506483245070527716396018712196552102469185120822424825302485556398943792337313485413075761554089991401271401818901265612011035278868936533196519824898410017334677236705403197123721182979339485524697740919644993013709413587649293182739738315046600007470133729885749886429232346311160088037167259800092153055894949471100855786356707411688025534985842086591569990849917102584696459983812286641854535720089200358391262122577029876084584063634698295753426349203487796666653726544570521901642395236300192333676156515553335496768254432109910490447149706051564819875037019718833156367531305547424194109634825303008906522246932640069114104656333576087285402192054825305863499224352669625204009917824475127323144698533501848181455831353936871996171299082901232746206414468285592391001000267379955714997795877442393163869205068697326149459362093173994154298995442612561900639399366935534240075466930680512805136413527101683942821557316295882169266077469786986527870394073160593713602976767177832799571929478426432661265010453475607325412825402448269851838395525947903920790231340735810204549741548863426637154995432535624673080025240244327977127245713237702560577207604173431703922464936661324551534148419858802717870856530017906662707168101580851001189922516297316752116224770564545551525187623280317587954864445576206482031647145229447483052762131884365599438198706127434323531070753623040059430760165115774451541915695460342419835672732641689275030268507122977098885385376228827532346555552533916266827441980785482099342941650659943458463449226612467884944577838380714273701655260617894030123984158666487811629730324824718201433471332692019698887255175643416916298572932568513488006403803543821689204558945577665413297559997146440022890730253386888050393308948526041931955866238692522841791580594234029010340943770568976155364159598112179432014460670802778509712930748390707977845940447528925592851710292522643510297109577196170377484917606616222787043518925627582162128220784069462086278618697045840682847002658490829916890834677218504371823752383406297046001146511497822548287542807597546446265753470137360556841031943489253563984884541700785903258354769155970993998670606084842554251430477754930553724019673637918629291072770412085701287971445613587238370722967287687947149926050861062525975782620641822569847989809830890247659310656538204962620571638024396484251609811287002578556196290920931249184490287075057543310185014712119779643558274906414960510204924158235396492690623251299075667815314881475108310470547378147326374669175356692895391663126774653027557440404014730310999977818853789974402070459868434972480165473515089368665330492971993859193159307375968143382362683052120996635648020225960502960388791187603377302443455579345290830068904008484269750973477296970376124817614039535056543398716093621449925631816942898968595759731816882924768729579787914640618426435194468739214968965579373947557626409543871083167981372225232859744849495590097746897986008310138014214759300565565585)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [34831632655242214118401,2159214076980512723448901604359,35126023839124121129995,424348607145176756090377231,32764840562511371801617,297428959638095568348845076,2357267556533577324573147829270,20690504250582622887026122622178327,20447154954256206821151155791467547,1372184672503469469728330842999766121255970,11240887867063642683024572968555576853670597668,34978918342278345528359,291386101481428528154743849,1372184672503469469728330842999769879417898,628608254103506612568437919512816461300472569293975172124856489009,276876482834883922386097204,28042438110221288936502,3549179592655148088,507767735956113064852329529,27156489905753658496060,4120019202840044132796371833922,3060342529211758617482721498179,2357263929903800535059519706181,227305653569584767202825287,1328622551013761494998710623256511149446216,25962752021863400093072132722431049,272040040677724198036313162,17363723544839014147705009826632779,14929656121781454110424799922885710,31879811277092125316176,373576969978889226459944017,10142403264407387126731452154549333,1285060426603059688532028894389884639974486,295009779833293012843762779,11151407181958336186810037569266269074692445276,37192905966481298560094,33101942368427631102561061720888415,85080734133492979066594167933251490920,166172729079313701009882182610144007273,291386101679666079012164715,2416720116099134423836301366380,2268172147088005049414071227507,2297859734160186512993977930868,1328615239529489181628094001259475736663157,461828554846816746537981047,304684728399169200084915322,2287990063768852693607158781052,29856964820279730287453196325000318,301058541308287839143498880,3892234614885201898028365321348,85080734143402544010713867017989526665,273244834714925284021343370,3050356800613450082206221505676,3050424501049698372593137063054,4050661917871631396599383659664,3050424501049698372587767829649,18243686561005654557808087485114705637470835862,388084079850297963568534679,3773395991840137655824617051288,93181881037502758783444672279285506823194723161241,37193104124837518546075,23041728536384761700718761183351964,3763488853161210035830299432094,1344948793871870880752887859564388374221987,2278081712621339666353735013540,2466267943767591068163997635750,17525824341162468728607610947966121,261155133526676654541411499,222466703393909317098968237,20203587747834056051599560899499182,1252378029524269171689478568409107367924915,23909772878988867474612,34241282748907394602166,3763492480381408725489834431672,3723877189608053051911195858106,696975391846130435672271264922239427548348,2227012519653604516969650643044061765899453,20284568800803837126079475362960576,33059303711606328693955,10527215014066920793875191635034399445855442120,301058836456188616423281865,295010812923025336249750730,3773352469772257303688146195659,85080896432393560500852723380489983180,3763491271455481086042254513359,696981374102832885625458337764288428250320,3050435381382074904257051628753,696981374102783336583550101968689448752338,2466267935355065087440246281428,229723357652873638582654171,2515764992124333304572865615068,25962752060549764298615998326019294,1802636566058884298466207143136,3763492480381156539303864472801,2060145022143431281212756727010,44214974365898902536844484252674918008472383722724,74445287386268799915788224592718533861,2387032521352242679496432882919,2416735833167915194939288622312,2297896000754165316753297773801,3050406367162404153156858975466,1355848464654430051047195619345174988788972,1339504275433248199851735054784036905620717,1339509593156626763700139595885861079291118,3050387024349290319090063152368,3367345621852282959114673984753,19554233678300153756698561294374131,301058097577487400984384757,297428369414349415783273719,2436557382677474330519436203256,28558890586300848794977315641627897,2297892374567020304221400700156,2476149696628070683185024570623,302264220284781517201020160,391706724553847431879595265,18662085000253069805364095414375682,238184952586128548187149571,3377203194720630711663431947526,272040631477986096472167691,212694653870081251430629978591428777228,2466258269556552562587142395150,20203389670174215473067801991386386,165508034338014074766343396832508056854,302267762492004611255801111,506866027009791421890204994470426817525177073194640953306132682070,35049241881443712377145271124759895,256318840042486368486102360,1252388663185748384757096466343256909354330,295010370201167567222084955,74445774203715786664649797383481398623,272040779520321841877620065,3723878398533872664338930373987,1328619227943772032709028363749855564862820,1355848464654271575379649358963465453770085,1328614575402279006253150736233630898263398,3525801946881099899862286210408,256319134469677043489346924,33060384707474399073646,2060175245436675758910058468724,2268149173217337386396398392696,243021246520722781740602746,308312391481989175639512443,4090301392622498481252409873788,34481304688683962324103680413308286,85080734004727865674042408792043951487,3723878398533818590357076350343,25962752021863400093072132722693512,36602663981589582615970,15416473566350498960768513977292197,37192960029470452225447,3050406367162404153155515979176,2297888753102746234897924625833,290177470161176541125088682,37488323869908681135531,37488324131594596029870,36750364191114777007536,281713661888828962607142322,37635645810052944598451,36750039923142027220407,1802636564730628653166572017080,19960278086147424687361585074345401,308303831273890294772241850,264782501767774642820322747,459410555597586292834473404,372357417537512892522468797,291385954105702490733385152,272040041236183747312162241,459410555597559907776632258,308311652477198167364376005,291384329711228145885451720,264782796915679820830971337,454574999820965605759784394,2268178192159897108293098444235,2337507670653596717376547755468,169496610751428861677513005044418155981,156867484299486894317168105230293472718,1238086335987229865071686882767,2971186667866548685143282324944,3050430545678742395942117086673,4129922732009214690340228732370,165508034338067274143558590414060197331,3723878398533908750318340183508,2812711000024906160493820417493,1238086335249071865143640233430,20284578701906152033814639065142743,10304702164991478743359784409109976,33832327020622881016240913838642649,10385831800987052239343518724789722,9087618921352024811390322480584155,1388518230010332960713868449302452222236124,10385831803401509677656611004126685,84415876746671973370733302711711667678,85080896432395979681468193672747455967,83086161774936595842370646887915394528,85080734143368688774363780433075672545,166172810535768285987940306368754324962,84416120135610193864954839932163855843,84416120006802767036113277992681084388,85080734004719403193737504735049455077,169496854308714830139764693340192052710,5575801602602520441315007444661238847437477351,92813695440231170980722533608177360453465528866298,92813472361994466635726997147289197172690175038975]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2237991161835915978093656139418757620879208906565065818987333047850120215402515425545902540988540458325911527531287152611460630773183995076958288034516112981225730418111831485129033910690054714966594944351103883340590092725243434217522925617006333877785531806986953823011525853028939824612504271255571306674165943053872199368520338731692611909462071338926406492954846168893126237339941352810830666617425674995089339987285794646233086094358287672844949001844691605997871600097593629014190307784428506382851894917524218911172874218410772568023635413685764439296459448687549513698011085208109603520330060139022101692517255724572307888721248395125611427462887416785421251916948432775395971887663881592072340981394073306763574660515434035190900142093673729955761250963904015819230624328269046384986233553079061541630245272240711921675005066961285685126513060072756771140931398072512615161856363283426433537804292645387194201842444046797394709317929919426413145261347877795694729327355408653584166498892518670023790585333074299165032646457982545978830861667907967263470493830717735820861152967322212404488578876950658482695737549504798492214185679208908248354988189854747679310732262850168422362737528394853937779469285899676410885371175987174655071312355748944625989788951613957015162048511130730037667733626276403665060643527237098136776140346908133938385526072123619672252164976434249268511991369638388922293511126600532541477493933681381980126800131164542247375373763217758471402352314564484818010048112653678278628319033189501540915983684708217920115135177873405012475740205269936240104533121600450501373124242580211381293612308150003396138822825942499477236487882158892741409198784148180929303262585571131736762682333387878538408332879494099757083537933635769891993142764212422146745439976789036879453071014878749759731033612859293133895579469476543623556339309875430452562102066716695297793628064990426143407296023145051790108276644780106893012742180726584121198119874275468748193764528884320969696475250121233620526252500914028099435677190737997695123560000794205494904395695841721684329510928718806233049430351979437340811128202977831930471806934775475703046424197892487937900611612914918045351754345885160250534551041952709924241433229368756998129259814903438566510418477070704210437636495054269340513321092718540975021936095023155499622616628488399032748575441068084805538260814472016982832714533199042423206127618133018363248220950248844250528555726509874657127239783790898028231190110767510523297180273355771786381645845414073866564774188388860728221701354215980210688208912450696521746963759826384533513591238070165216516745580648307035300231186801133582487675388351899006841676368717552168627240172265422304094200058353615046052587475985636682526341209756122578887657870580661364088488517911847246744718709038830123963527610236334898444531035971760625871766748064480595631470890242063470950414824576347858525477139797332157218758617825778897219796922503563287144784885310533129974383080520632432274213794843747173005328325583195019937547585804075938297121784077120477780566223416337916807486303152030348370018244487077885704084568004493320603977677646583536768417606943287965655176604407451054797730932639500246398707583373160562176975806177909784292995876326225167303797152372655477389252678605771011458597693059205411951118366051314336674015307278259864943648612363439053246331314490933684053914610154585752721945034566507202454354805918037436782911324457709914771523916296426278959276528357857886927340720508914710633447095271299448876694097567461344476189557377249523597153437704728270033560537293577631990200976815892468100533773294990871344287809403997636257546145667557913803685837444550559963179304881958)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [168826722732649296865165179833790928386,3179183572322485750752964515335,691534197289090749127813928426111381804553,124297584913594439719622574070254212626,2387027685648964218780174816792,37045548195469024040500,211586961295173613380835060,6866412216730419910959883594036433905282833476157209450294,162184639830035606014420612500206327628,276871612173775768615229267,696981374102595161235098419262841076455362,3773363350105066233696604526531,152215024054979786428379208037089089478,10884048715314325628372677193788060953799759815,85077488393296385530404268844738582473,51629064364377793191532061115490825303745191830886566247438282,2436534410725430145565474985931,28383378247256296534844298835650163141768793004036405603351767302689167344,1254955414456964542324179254285827345694172512493259668976056373411167416876506803848805029887]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 349275137645798907663700880502983173997212138411406438627551124102910576036196493295153092832480820100733516788584552245697061422852618609746965400575569954196646745733389221058934632390871323515359576174213174538394610760949334977692398235894009894032414850356572978946530100727819087089277130616969392974199091230892901657207151243283206067623894836534807936624823158932631966327399304226783685580296185731773974554978263403415462966157822236214915433728664410763658126868802846057932374067427852043465371571865284942293794401514473916791604803293111425410628082267665559551336444057412925032998795095349331672248781507286079049221552126119151602396413100579045921535151342764700062926065798498380437502806524298930427820211721145521902732205002348142766215000679039399522103773203377798003563572145152006987456511762637699918866778289593472950478285636129976714420159485511951384058110258206402601467905034730780604636139196736525800807652067050662862117776342088838211044725629160467582451338193815722386945075378510045461370058278049121130240414921490412705526979098121897386405039184615239624556471597625133873510659768456870266912104679175222038562215400024294386306923716435861771198780581657810291742564314430171344593705119672190310356607663084434326220543155194717612655438214475201384971519450079873785011119766606424279511975001277862286435973944413244848934383753865176131692283690438832516485513058032144252603278262243046166182701922662930772423008904932086052425499217005896184649103737008675988828073444718229973850116555959862196871662511209991389469169386146607602049724770394164964963353244087609441974350451176341049102141439637739690774463931735362269342455536607150299362250120860938044927444034698968329298062848466352460686911064392565237119694391983344392329382303080610259572238304176642997351326520694552506064696477291047471150973916891418695705804734615693870849521415654488195791770480174931491714651529780157621437953328438079768244254434545044740735146326980036278279758271268550188408353229965416235301750330347018654914490427583418509508674210371685072017159670413469683199633458916258745369804604015644670104781182184173121033471719086616872314519517420815271092282883173559146574778443024966579448305047909676593260401906186350640655350846112895919233372469412438284862651755118675002110153968150852202152908518736578207466159279938122802407484334381724316926946471127392653884948686967675496269263539893758691805607594710496647464241648030024508711234454778273089823642724446597012104469478265947402505480509414999172539698922908581191815158580115749311983324063489234528161430387442017388478591694459163589104948860414570045635252948979506099922614740494058706340734910649971235664843573837814191514963228341335266087018434004057875537039966739553750167819166074401024117584)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2139417916241367092773257386180,1225158098464197640638976570453275650463947,422945294488315232617322990640616769927539720758353672167536630100,165508683404873060615665869155901053274,422945295542702097017427203527841909833350238522731004369803581789,1312285673114444129951001444382458701879649,18256347677705395673207877080127844,1252388666431538102576177661246607650920806,2545511825121757872082010806645,127827372009147335055002821094321997951884370654707110965501379518400674870749810427599346,118871789484450982937774587173117915779177839224358939620865139027996648054586220078307839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 37318864380306996767591499054028862772050219838542730136078656763037108423874735048488847468568958319728187221730924751710350387879395875049758221398126338622362018529529170661648191283847809223141687556495101283544379368598615635525057297071008350658239279059881691702245536311128248442378633646997915077162470819284957173177046644840575440424410232554871691977195771083574897237807223781605862356640322449327427514298246526479776416595144200654109235157133424207478132050153019083632235371892830605142060820589847871846419740880184966631785656206306797911531865442149709213061703696643128484085938444207287135386696498050779801396087667516999674793583667168941042961299298051387199127219860996448106706732476136791570604199304210039648737685265871223144489709703756220112407605818035654271523438956520002286270628929335705331291819265039015327772933452140215882865528081516262104253185865566463275350756236778754487629955194200341252054980400324901883450383946449111001021719955322035541285838484805704596716295053786678165661134395374193050498788366653480061406741744877095565476437183450361688694678598908206526020339694065911998408730303940867622005938727806457310347064026416418138442726958738874479017502126789449744926951566097603404811439818264706901707639945753779214226493610776311294986403680470820930249148432188071989500393800760864842374014738413074413666037232797558752732129168014481920653929680608716517396196975519988019996229970440820210028091942203744128296867960099095098194694102002179952535018441210306338258805295584176302565943328745151763670579306224384302169115809697448472201803725885767245736086633928263462581206256837422884441446484732296449792094824149206965406268915775050009330261521858790489830856246091007694050943132219067388713887146102925122807005133778230496611400541482048326206395372999912603823799539491955909700638618029750981260582479186858618548973138366363338863002300964464531021154440068013354716609558632100672174163738506303524097195349748759254408478591263444990626850855580561870696413231071343861074591474672379943152326086963254777594133183178693653967185744698921181133694681159765229284223344353906852295151358572839918376146885155322309728450249859537828072668581051852994343268727907927779309825419349313272140032174268144810370026492661013230625775549583266077650658974678459283274041596350882388939027456393314892761231594098059820230710033405077473149777168380608092450203348480438469076365459179250477713109086430522119804633637008977707842041966256140907102581618913455972947533468864519314272288484925901004226140658521385473239170387977813123565029696610461112275091440457586384071022408007440744242967666137781146200855576400204910575874512392892204686234658509813839019248602348652375022959717214207267146927293093765)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51629064268593168044106810380934664297795376069134968672918064,6302376009349751958494508265251769736643633893916845972151,15173045035815905433875984374504121,1743228743095197694121862142658,37488324114002409986769,308313128414886849001102039,9902565447515928530376790360522188811409234652,284121477454383237738666719,696982703574088819461061451322748981091040,1355827192138223946217201329920690393651970,2228535090779487476296339364629,10304702164991035156725125017770779,93912720999234713498951404649998138843116266593060,14929596692195906993150097472232230,35420883443539787684651,1822460533715320677875035839276,1328615239042711351140453911053955111787311,2525695107773648283055474547504,2525695110135119790055116446513,308311653576219420471171891,14767307704805603044536548794768192,1306833179064180500348644995539117239114563,696981374102545613409348063619647491840837,3763492480381246611295070231366,2387025266911683102404143881031,165508034357877941549583518699970304843,3367308141019678070733075487566,25962752096817538851017276697385807,220050179631829449866517329,290169058301530614695238483,10705577402895227051768684609425225842033367892,1355837825962190206199009939042497847827285,51629113488043450791078826855648552459861067782673213296646999,290175846847588086878772056,2832519253416520878227651763034,85080896432393562271902303833058974562,11107110607826284781972492632403824340811586405,2297839181240535336186712071014,11106936357996330567418567292854286210001738602,1904776270655681177296117128631701268548673789439619272748406310376575304622578540,74445774203719413442108641271005518701,2981114375553048459934852586350,696981373372557189079511717144487114218352,85080734143383198392956350007671036785,83083646350101410149633305475300072309,2525699947904559663630645042038,151133585647605209121987447,30830500685095895032000235791358840,3763488853161210035821708483449,4278471909355921905637561998203,147559723966075511068668442934997883772,233954512971094263882655052930997033853,11107110618461406980922778351016052035765869440,2525699946428766116524559080322,461828554846766162560097156,2221613196508886039370622960773298802334601,291385953727318742602652555,85080409377227021309897257387905948561,85078462147038647871397899326131706770,3723878398533872686337485446036,9991888207700448399218985484857600946503326614,3644650234838854613822638234520,1328619227943643248255921733129047050492827,3050387024349236269293706845085,2525695107773648283055474645918,2773169452988929417928004311970,3525789855851890215112350800805,295010370147117773816503207,28559782038533991316110324117019562,34831578539474889776043,28042221911050895465389,990970050079479301606182272353051282119598,3852689434724879246971749145519,3971531678496275753362065071024,4040856328371111521696307944369,3922014084599715015305992018866,4011145767428262395098728962995,3852689442399733719911641062324,3892303523656865888708413037493,4050759841010540090955609021366,3931917597239143584565293095863,544800681519025995141676265387309149722155463737547705,66503900343717488018932244126007916564590887115707,33102695064989130917800818062859196,18243686604871395363286530539244170796186409917,66503900300158685298708976107765353436613080980414,31885750488768997386439084376759231,990972708859989429932058085208844562209728,33183824674380810056619835095456705,18243686604871395769335699423293316441055632323,120968835235348696459057832810140605382,990972709833663945243910389796644459846599,149088332505466454778782466685675837326474728840136,8118162779814186455793959035149340271391742922,1802649865275917742887087381452,1285031179692375124935211072210750327495631,2337458099824367543779434044369,33102090922442304257551995165154258,1388477019642077752463976083285665977670611,308312390563109695717874645,64482852036075087089817425916139774431399509096230525010648027,2297829509096108651813865266140,631625222361400860412625312357990850501597,8118130106725354925127406955185882530178079710,85080409585215458709097398054878616548,271841891267060931991415077343540222950,1263281024756160344089228551389785028762599,32765309057824266591209,11151407182623355872518322826309428028532005867,2466271568626570575576516303852,33059159596418252839918,220045751854805405780188143,290169057761098659410779120,1399406600569778735950142504601924283341812,1355847134452383355392754045316363611479030,1355839819641795859770594432198291574430714,1143451851028764133289833205462208112172049591419313151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1979508363687183833637481137432118768130171306493950094881790486090853801295194198317860153816082167798769345514935204175427744719530737455599534877719565437824073457923685373800635001106316989322978071051346433682918814939180726450446654691203086354998800175098020938327655469842570759303870940936715003329168349189780861545449709159210810500118933962683253333265801446095941796275807260465410154131208658602381028678846117810200095298365945378936863202668747177802706909627895537240798095968153045162577739030310241037188055849200842676147158881041596147457822803009918700734834179544271848611527589668625885565926631186314655625020035248185462292802118936621964311497206126121931986101247494154341457701217327867911333356246805993023169142921811533417355210432149647372501791236918721217666900258249825600832112626271833298412209465126144009909161842380388415405303782484943426824701477930122426934578061019401679713711860132152146307435893314746458784343190059430608254024426489550202969468550523334728855509693059333275307372082503055566473039297028013266327402587991905120535243858222664062394746714753463822783615444499804465217973984857250181946212870836561309395153792215785542057115312232628203488363564678849178073590901201568725438238663402198237997212318236804749356092993162428110778719011790395656852539289915330654900567403920509784101199278153487683893841672996691304279040012296817884801802781455054492226631132902377009476949622716557269733494171135912170796384448449436097579161352602059710752112728668614816039033355442875654254255509866454176892077805271414140047183289746090839558906685422389372999496134543798710248553594658459825022435519517172528173232045587278210207940217562193304688145577748153752104743990523229122167721273975883207460940335915132008617995848530775607399074908694764846364173770888914574769093594383941214125883942964015696090798137224743651131641665718781188436986400577305810748634961470972949397453989906749995353231911684327831068409682414543841096632516253431866249088263815952769380753205429122492842576281520335824484728513282640370138011316141421194261091773757452949808235111825474318201054705272983331332538079581521440880965731059714789033584708820607409842137006130319856604178831800093107674286964589607969403548586053345382786253954529047594657672350233482601066823992383473232613151342234550242580145002354389625671889847588478941469498734726567536143927506279619051311284822250821587709203914159719853332168666891745588280676983455134475441806508553903274561898112926562731847634978277768938500297442601425271001598798633596848989089560471191038055031007074912777615298686405812837326487118455800491485590265689843797899182459266127073999538748015268208833240910543445879011947679331337389602492009788011529753253656142239579971269392074061707179667291921685328882346714637451056431178224605023266943830545601191120190334214902552553633906373718472802671564973581698342180497106910669442677973630956741691652781986727016770275526503428822808565853097959580670507604823115294958612216929058752615027136311791888196546062416361716301698565905957960598063521513332102726322078298751913217604471341708245427322727037977510114190639080583469506947566105030174323444538549972206592679951595485871445559482790788739119231140424)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [42186938439436374147186827478674875652785501395211038201245088174501043201,2386991416988733892787251747844,411052931922660649335397381,1822439979614915722181572041747,990968718254998329044074945983812185758741,4040782583748739252703300099095,960869372116263080556467894140958518139693864266701855,10385792160306032874743317551553569,32210268956585868438139043085229094,23041778053986333115929757148322855,2109665039205212408040506629160,2466234084398918037122417466410,365111831775401148487539756,3010845486315054446522607606831,31879288760580645821489,220046931581717402550443061,61871577648297501452513596712325647568874618213507180091612216,296219591114641966700993594,1851221156783989188807646457891859437591619,156867484299486894907265715423952968772,11463971551604790058553810532699351082895121490,308310915688428876219194451,748372517757460909570008462364033806475106344201034838,93181256578523579933865565909221646963705143565400,25962752079892577376412467714366553,11374665093064539880922116478807399659510373503,257532193477002053305343127,31436620943808122166424,302264663042668083249224967,8118151897426451174184853817287097085524647195,769333008953827140048085300514077679849904452590804436,85080734133488140559410610212701117918,696978714185953157066639443543866603249126,299840462894860618373438952,28383418785919829410310819220278888498219962661917140192530494191110626794,1328619227943653189254264878094404864908779,1208826539343171935518875293334841816456684,1176138163821693150314909215329537826168301,5709671416650001301315939864410575332089273838,696981374102753636903678039636835883294192,301057360662522765765615089,9024387428484401261317332600338458907550827539881534692851,34124687504328952662004658032749586397331002818779064274693431161677553151]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2989361249095400530108143954204024409485139774896755012734845479575645348178430338613783262030166977431819179459155304247497891883741779187977425440139966422188553178612623865062406090448950679529531404741921934096805077835233271340144631822103972174657195493662268742013956026864166097330467220405065194904087603475460766523373690078769608094923713816695076480791576287266838524060889954833336712787184701591348712689402175437949243991122368977237469919943423623688642734372900541051572304596801013457287402649143873724261302443245871521646633461248077211548157953262220993426650963102501644804314890253292939353948605163872028210681171138921114562659138210934925389209372870785776203038280144794554932253257693258242890982865798781007007873360958983233462466932572118220070343403334010457300952232460018040149417207659394788988579477050378326657505405118912611317459364771727004155908651016738612273352050055801469337112450214966643841552818746375908975932111404711308790106549122064113690082088791584129933178193171050665390617968660205504759213329358537347300457397061386498491620886466030176576325527497646066850880791444444324428216089810590696187933130266752252865689247169154822686809913345283046546475320198274995407724014900377166217060864575647472519054906186123564432929030868746171730125152936652021492114308890312825711261310898078329489136957597513172304268648438095033015357168300074373297161144454518432540387804816640257392329023347723943335740393826422681473188331944796053572558836981521022256824859034899174342057444934762116071922676642261212088859691555313226706293823110921577641667435942147072590354247855629778897298446654428639686728740389225385324001150075579965526149962885663747971146732339021348302432952052551944454214175098161661203798433134241273620574205216844043284283135027994040898145495205331469674866918269070238919895833389173561755501375402269753770306648796733134582314534993019434447081518806997180784117001729629195254734605236872201140124065467998667820035750901328949064800578805370506341167933215972626016016699254844213644796568840506820792365097940538171411897532488282783094631451740089025741996218103254973425887372877626648246543916463433213755856530979943408171824936524359719813742286086256040645707853893703465601493070270123256230281148164020589478258349640102763094469585765058359951049480253876767802631756511669623691541021209517116125706889609490579279911776308457408477105413942311069773669245248331791733528569169010867759608480113637633733080193200735586907581933353457710857360264861051520405371539905311208767318405254423061018153968394879241257044045188008268630349589714285917552342986750566288605814625333678479080423657632446452493380842860733625117373573618241989685030484841992579111400651292836180610445933372117383731316894593247114574164750482199515754089587098578218681405252883549295540768910417970889045887769331299564139663065796300984353736493837527462177636437679390294458181757533240655773395584040)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4463010184563651507272618702613081220157951083888223854084,2297839180797813474023931682309,9024387426292149115675112204876121785485342576423749033503,169496042893479979591899546901645303329,696981374102753636903678039636835883818624,308312833789489383155113601,229721881895335532666101381,20689860445591013110150366307753614,85080734004733911041514707424098819729,85080733895756500629881883407323930265,20689860445590422706031514122198685,85080734133499023252970383310095785631,669752800788683434286889241210773744262816,46773628212513748399704158986458145880950144900769,156867484309427893250410680781767384738,3763492480381246578311063051942,10225355049705130874139331673550047568729944350164762435254,7552682826435020705162374458199908352498863321076560240324,4463010184564008340979847633418707306830488788787674685140,17530454763806082543338098036985641657158246105,261208068003999254548029712580201062106,696981374021653717518250292483452143017692,85080734133499023252970383310096309983,1034579368331855534931004816516127762620132,4463010184563651507267965836522294706070355044670616018661,1023693657283116304413439564367795064610534,89526610379139208924393833267252526167207373381359,20446937057464855968809018020732656,20203726354804133578029102169530097,270826244305052593585823474,1034583358044301740790659934639593640107763,20852832871399801869550632661982966,2802916281410876773857291804407,10304702155319186526508251350572795,30830530399284500387288126004829948,10437957562171061601983146912015370733758390014,156199705740590132847743722048825990912,20203617472902108736125902931042051,1355805923841165140100334134932865306795811,696981371100481597020858298937996871638881,769333008953827140048084438899347265939903386502307686,127827493559359155349807657373488535346339757935230082530852656184445939176340535200620438,2139382854588404916952391393240,422945295665433442776084781728663036938653577184375644585701842905,85080734143368687593267697174912049115,259945322245334287285592028,1252388663348235449807536015279757454942174,1252380687980260733058300898848656166952928,2069085621009909248112654954242737271906276,1355837825962190197736086479882324595646437,696982703574168036743981425088602657791975,3783299521305122723869572931561,139218781199998666204364634943507388860629688000496,5149968559700304412188283319564039038169642498795287398106287244779512,287123632921345231827787419304745279482,149452280667112455668379081797046915425698257772541,18199455305800794444416785047592968981414354943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1577611304832458443604476382385803089630355054639447260422954110701437434502408101897121184256641304654192786246575539754757347270005517052590431830820926858071593779011708166610384910134329802981581447638356673400413169559396151290137561532869472348701609455293714338499779526682856246059924221589268385156073276357074892160993512480932158731861326556662624776130906782469419703358507053642113490274634793229486130192464959864044386992295944576628067880109596952558511029116895901837724018991197826657046988770196933719392478881036816896248266490265791196952458554183121471421901520821567531872843185662812666431868827104780556189588493442216171235696282906572495534037303776922209291799538013470476877524202375157809679698550972290964343909140494685076526492608725022154176609700008266301719012192165733986646008656339788143090949997662494275517666390618367146873771260597778761175823705634586665244342939744011994234356240776617244693893134809649856173432334517379709541038225175442006279327837297299901491819124231818784511220897358915714651430482836261419544672885602980770156264353489595247070832418068591562349204859347058204323758240136109983095649527310372052742181076217875531722010124566842394329404179435953158622020762925088745669271945643064753656767299279419268725231415250339646208228910585859900889796632226389431877032659062306329361179525832739398321447757259088609683141302597456018454448532095825354332440466698777965258308265081071249591309524679410827922820360445663001691471135129299764497934512509484803592628824480433978570527227233316917526353341430665386592391976817895125329935881937042586896648945515751879652887967503592890248609787370947956922267064580754608775305375767418006650254910211440395204991472414941564387072271126381656417710517316189123252596875618187679336118046246686181083294216455166353159917631186254936601389989578300560129979435628449311972267601616149654886505413948919465581063767839190650057026622761098683409703685385017705453011105736590457191436621806090706509059010762596866453309691886141981409838009056519581723606096626621163391585499005874856142995515889003780538571850187219245147495649403618936808844760867927240592133174497944694530629514127453011322498071605625461501888492590856595099042607541566620481582090536780882397823926990932210070178860034892582461580155214263328959672818367727141063947937584216511683782147318272910348315855986577777314459242208341871617456183763438694229889822963951939592764352876899846616090963922968598618159352297768877123013822774175852200046666480094700991335267526530847333822654619431312285444261995961158896969054735959897210133530742483317880941713496673415264209452745794601179626559678678394693673783305165465982764542189231903487538573351576461455416139185832405448082196704274906262476947263816680453935688922192908266379594102334561123234065736154991356465405643540351732570000371597459433294339524606231838977168283346731307714221178586625606713027868101566094952618775898152414119284525969941876506164390941633)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [696982703574217560394166525173456816283663,4463001200347533046147302429407809510838138524631730167838,3763492480381156550302202994722,990976698085717242145536799837013100863524,36560979437936129340387350537876065117849158392203407818432568,544801048009635945266296415530800919416001577184337988,162183666145628870042725544627421126727,307100217017585012958994505,2297829508800906703436299935885,51629113488043450791078840147928510309019796820743816100094248,921958352702414641652853530386900663988779416866201903,36750166096499361030448,276877220524476501689409841,19148862829527208778926990093394226,308307963849053923833487667,308310325320560923475386676,19148862829527208850984584131322165,301054999191141123334381878,459410260233429169751367991,18661936446234854623263253262442808,2169098254481609867387779129657,1372178694709917307611757656496818024292666,18824344275869520156151146004291899,162184477422205975481012440313932489020,1267801733813660833923711410493,3169263123504034425896656478526,165508683404831952562592046547405054271,170826001046115568353288879956286972224,93912720819558977056650932482830476799304612618561,165503652782926831632066635954174763331,10304672454427731124352693495112004,10142205125085246017967721440158021,10385831804610435641393031767040326,10385851615280202633383372511420743,10304702149267915897954249730957640,10385831787685473950608843332297033,2227012525008566701502723564333338594582858,1208809258729971744430760542055930711974219,10304702158946406058651975116923212,1355827191975905247057176412669874427076941,8276074915343750101992632363327822,10385831803404314033122381105373519,10142403264407387126731452154257744,10142165521884764038231549381878097,10385831774387289934847916773253458,85080896432375420562882314982115385683,232516634601523581212904919934787965641928455564737129177157188359073767006548,18199259339045386747200465516882719233712726357,83086648671663730686843616574586757462,83086648671663730686843616574586233175,66504034169972733185098297850799973129509641855320,544801047920367615633296610901182281181948448369418585,1125538956567629840862081729957992614000231797861065051,2525696318617334709435624005982,2466261898843615305824466575712,37635591797640520966497,10385792168765562006875540051239267,66504034169972067191896552344549932397566414233957,153831165480974957618437477632139277561242736337255,112543744204588244872168101396398259270013742686569,422945294488315232616341599959536539366316494613181777876165239159,745380458396603520802251128871534565138731798886031741,20203577850363389209749064449302947,422945295567222025671281398040982303940083142502408885464783036900,297428516934256595875504613,3763488853160777663870545043942,90989360999756700192360800262876576186700610085351,10884026937243897532069148304969246812118622698,83315585052697741264693661280884341652025735291374,2268149173217337386396398952943,37192960029470453768689,11463966107086838174090522031710536336195494386,297428074212398826846364148,5149968548853448087524768800466336656951495453456585930833270789054969,297428516988302005459689978,664559417718400116904120838641510020247820094964179452,28383378326251563279567586981870546489414679187172333754943604501785616895]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7260003227890428655531887919253052487517124706344777175195458397410269081822088283266399175309165917766450895312643409107064198600172397838606048236922858459808007479726691191460808333814170438931347020764414694354313923309558194064043305835905946518582211939226896504138297717154346162337590330575456259494392510875751757003258924131739927523018899640229324287436751504096596618570225791617725940313227115235032738281424111114849445945369081187678483944229522249234218294751002313158594192543949384178231845181324679955053866637842514761695991675030947013909682452546596767224059906706097366851142904186399704952791103462110811657069935628858583354800116810578157980714408452771083643216534766357394022666020134256851886803165911235593951339940670536605817731817854192479500083701179417264147211892749924868786418780951465674270908912804067805035369990859349240787612009892177423449217858030898174519962559928230604751427215016392365152013959180485651911933057262571552814412509702157475832156393482069305125339189796194161839312484398397515588105363982273888930500316683259383435553053081620155240331642070579045277654294004447674501717877644411306550223938740854044475053906886946268461141733253261594284693958443700644448033457879833569654952987322054891294305811355663212630896565953793474919251583631351717124722338363631320259007339489207799899606987429944224296484782702813870016298819206567364120853676517240781549789613044765466433539241942594789887350677748887970910463003853516694349179121136887531487039090451634518634912558265802828264339027697849067443406079153152469139981819636572206010543266909919021528568788036743527295014060549718828297020859809492429330470138838685648154963860636541510396120809951281516464709546808997085631172662738605959514868425644001431497356029693606534182543175592979291928315059472980827915741816258353231615879544368754054127082837868940429747947926066621564726165226736951390904059384856570675144187986651550123076614661557236591544659776125320066347204576189862317912256185116528332343500396514195503116435354816417845370724838336652508592782929644233072271878138478753633752139475376843289572142729625094462639097890740071441158903580488857260838170703073725315707725078613407443520348035069393919292241239456705577213004185766372051745685825929914153457785198743761462010792851282481456857782874084645227423405383726874101342247970363260116541941162547905171155598970250138018083866194077453745631072090325937762002240493360361195144596554014559348615357033160976849680271474229415568866827659569964700412928512610262506687667180533342193579724831686804294936225486685255895037486351810740552436187231310510707002464557935962117564126945039949799771379342801620221399290674657622610354473590692935399820573210556536531203003978721495478719866385753768687914110872201404566333058448537309273685651718567429562961236316315822767854288237037679627379131568322110378005531033469302396243184937341468706530344828710788358265808207894769657629782184542177826286084218145251832157224341333434984881538870016145010043872603507804882298731101587028844205717072560118830558908302469047522546374745491112271302841102549648373)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [302264663042668083245064709,2047303561842684755108614097231221586862600,11463971551604627779462686693076286362866393611,2525669720921750189604904673804,2436538038388404773580211790353,2060145019782139935793348878866,20122368935419789124583008286712479,286548627387671304760992523,10170359503503142244224089604973641574497821488,155536227834967902260285081408400728988,280502669871790268793136029,295011108070930515604153246,29856974723800044570495400081400735,36749859820935689577378,6302376009349751958505809300265593555428526588562305360803,3723878398533872721526152504229,14766604454508719723234773482742695,308310325320560923475485608,90989450186435845987719400252851952122480102679467,11107110618461406951252111960214208200952193964,20447016290455841378974566117942190,11107099725436439614746487136127689676589573044,2367221859996695764190116357046,10884075938569591672701148193480755394150867895,166173459780896683451999504693614683064,1219692974476195613832425644657871460049850,81853548197512646098876070337838983211500058878913,3367348036162021218834153350082,760353544321270188475843083753167371504280210108228559,15603927253544073562933017238965054822256214446620585006596982108311128737268194255829,6179767406347280362331983491746718714275111403454825538523,2139420334092844190245998306268,2297893584083135722607916262366,1208826541371472343602591231437376753705951,167502768866715606147261295601824965600,33797804220431612355553,10214906550055105641757138561948351749762524131,6302376030178737443713528358466879996934620833390404510697,422945295886136763443848643683869918672826948645977720826057401326,1047161832409672213115438704771010782911081335332180579827780496131317056736941564898977948669,1867720093965683379726243306765707567256099404797526092570757684502066406008497151]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2481909062244705574572268335220272071571049890542763779723535613345461448009308138553312823891563661924636135849797439957432895220941193198547811688422152171990764399309835523754573564858339994107307825124274549470192111514771895333192664367950020419514645771831230572307452130769675869287740191429955442146325427949254859150637183482688268458087752620512995232464998708055074007075829857668564046590869569953185169900121208989893982879804619334878050295033364385053572961963263977623805395216097150571887554672377875968516255341520993960208829821044533473820210752508663952704262182835422888955479951332348988357279953839609747460606049205080021859979655553539637186827627517747620373844161864056090856999307195099341441741356666990807347180980723436208266125401442846780854324650244405989697681734206455531321054689096616813658539537575497554959084160381934880964567123906894409714479222431442554151255788788568793657569526949180109435515191477901244961771929922138154438762690544352893591024000988247190534129877585546734911456145906801527661421279404324573105587295939789454631523967681744633187253730407050854478985350699174821188819752685824029531459698002111273499799702242681310086439072691292033108629904458776643378657789408008217713446403148578177367465464288185963418670384589453841601756110209837092458084501753979230365138301324493191633132427307893750876612794232433034042178191683579495330680535812974604484586249419241161334740260869784008686169478805885245715241969371616845487093715247001181530788031531048152447665724480484646080870750528421936667801792827141944170353319938254697474704036788119435605910106948662601552670732781136914424237201888038928705953272353527239837183072111366393662106815482795729705072620354106862706375895657850713903718130403915682149519648510304759873198983172727971428338228877006908499386660769672257603910948098384172833820830486900956527195318211609987273714520295522027415311082326320583639214241871930255082846482579339993597404503856710651695626045668562078090717273942616233419527688103048618537200515214532498618838612258731971946268942515931480691328903229964425767617470920928256685823924875283930997048053544313835208981404867958780155815208998057321813080729132173522878367956323536913275915526030700481349895014214545218310956900159089475113153112973939172094075661278516637869659815230830554808664324534404948926592437001918523340560152820542382816092695705080590384005955056306464350160467096270844090930201957873598330383733276562498356913447271030032559825241047770095595112619982171831465064863146882726650198283358169875477311517343118650510086446830676917259469008542704968644776025770075794026055276672206316074111773560322939334999420804720877922506544553762572133442429580193167616649969640120723564696160640301650083275452539665138768528671625097019681024848777196426182177804718075133889005578552926040358311083329984952927512932765196128971392891054481807049767865900902275592686109194222507770072147835160217727798304)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [127827372120321315077568201265992527210825358316916572691922948934589836686718840446297097,15603927260781410531929711465927271049165340844229878413125100471400412107038100726887,92815345858720039486801734688043157191606284493954,28383378342697569777255801244653701213606663691950858599727032376857896075,28383378342697569703681048775484702358153527200484999076657291451222107279,422945295591741954325135543549469308477584365542614579708582339877,1383073043468622904102542397448981231379756,252573928226992393530623672071119349040,9902565447516902105846016080730133218926994737,15416493386689754300513593473180980,11107099729425665065231115085930628228119733558,90989360999775974160618361358769511119134738031928,10036511498106285177665822260178666558620116297,1263270388335728684155163454773026677794122,1263270388335728684155163400729831149348171,736403186596605101537315623704444768894559542188909901,90989093341833595570523435993649781287095954515278,90989450219102949561275941329747595485970001765725,8578349726623396807828745076719681005087523006855244659350913964416146834497887951038118380873058,6253318205167535530119271510226194215672428910383604639080,1822459324789465032247671530858,85507703845819585948012164492389623974696767399277,85080734054267234994841383487504131438,1904778991159352433346262487543935756460654314717239299164218383590160708544669057,745384844596557267524417969901035732245173690882008454,6106156720300499441908262906617206894462577118585078621582,81756933848534357692519516704634185106,11107034379256586053168942863161577467822155156,1047161832409701858607804698247689632153593865974635809825187166075206471429855973733714273784,1904776276398068949082957678012731512203861767256535241382409681739902129869334009,109623328077742219758339545200561737551474748368379,1633476332651908212040352438488915151595004,699375997816415603402307702399172805702573614374407081877303404031]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 710388496345075261107468793731318547478331959042208330324226737694593735315378225802019388752125186490190285282071461302903070612367503032336956920680486061793939468883049574478450659469276016330271067222193653640394795766203840248618862636661879212032630295813918367373519370354455757508094008124027737931191912838039168572114073387638920323266030631437032403123914856883356835015894154454168140102889486226138399070309033570109034641945309367985730082810733224134433337049637030853976781919062256536487684898450338726006707214532343959056346891201293513832414325535615772443223042245563693259524403128322255994518771449399715739461566905852013899669697733063885146436863011703374009311520753224921950905996340469148729924581097655046369181062140693860514707805614682416184640374363211751211977411081940535928324371535923052779539973244315615216560557429907675374852883986542316773435929650296134130677440818944858967704407990602749829883586065471719455114544764453483546180439100926539127754623361371584192708139046079022934729099166461306554196065303340714689804275953399417065003602038096321998635439091887336958220989437066830440478457792867121970087447134717537525793129938282939192492452512399171891187622538635409097180772078687238035861357191084377585954945507479695256397438681370753199558433842247795842803293853423845857934505741912558089132406745670641446721184956256172816592854081654586913675484552539223624839141570803579444964882096849721957838515754104234286785337227031772126539314091743154171491861354317855384232741680408077484064897642140385164323393722137406042210588873281817798998282139729643046793043870450130962980774827346824866547751094373568691368551632670883434591524366978899314040136016936831903210794993536277406386742371298504356249866896211110789460322978102388938525047841837544668965255625869307185054337749170151563813314865085068874750041620197932835101592345017437460423021649473696991581441628015268087732228874422692502030827691025391934690516736200637475731481211792835549853394533631938378224253992483559347630884069466115029508620080887557521054050625065672712422029362301567179828317069036294617703952216117981933392239133874807847840323765894977973373000083740259212216530298053099952318389052060658919756478137942735965491091728019142580596313666950499167290784276845406173668534356443864986782959763728163401619754236322337854660748603924163311715699907916174037342584151034081792793695168046363880076982403496208914192489580766572630790986382687964394029631117373293372602312538826420889007233099159320735029275822476161785585121992088500456101750386554217677479030120116166520955557301123065705240202182123108453600512663563236931939201649277743987175925274515231138363204294083062619849185117362691938392630890780376292518338811253981426071328282409538762768769727306779859389831339430228750702162048543876022551508)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11107028934738715318153528334719623104713926199,92816594765780052304180055466919360245711768561319,11107034359318003797696044744669168964940277467,90988870247249385750206958314161521713544458610396,46773628212527709188357971511901787840576546809578,696981373372557189078478699465363457353543,165508033872532901596220378094083680074,2466199027173480712359175759696,28383378332824542237148175268712349859075498141959916358775743100641781585,1355847133884495709248352194262714831021908,7356723979539851871327475735830738166860273074295798671257,15603927260781410356690057125013716088652347931931623341337787432219188012820523296666,70273907758993048340908427076151188296789849799150423296189822627073547105173049905894008396673099701,50021856612873308929291136150092884687961570778469821683804086,6228816241293457596871957776083671666105377870336945465276,1047161832409553601306798906256307693870559529414442052946205314738677138106550261044202088415,3464767863094488149057009102121092783343963801345732440362462663845862,4715997638236972381473600697589285497397752104089986824999775487144758679489173226024735949878882566457436159]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 817791256406855211313624558838106109140805687330532687224669639289375856848341983299951965289760784428640932219678237746723853344149784705209728722933068945290125325097882087390873285977838993269801965536973164333083820750792482369812478789655871980851050078012726415708101397856755565791894288164627147724949232528016412313720839647053481834192077697424060677821296970590974399487428230309021607812043689030948513743375217540423717655242176671283772537820524121979273000916681275613425603228140837305149133845703891819250780901057221250796006529242935963291796837813263474631785070454654399269611898697440969669939381772169371820032795110081336250017275838204893943682925449623738310319026515094799548157908410366898106634371781856620920084712279557251076090653512361665518981804791474786982254187604223689871797469985550635460476880942291694102016220596318324099840164389922555826943060199837030503604254927780049874565570730638489637441138087400681122816455846220693188773125602895811601823604720581372801177256973601384030550569731563551099241169054826185991685795938992498545951265211236649527156967716065029400110222640288121755981051113674983897425098401328681596454365212828239377938433681630364632867472323779346938683088863259018427504241689385839136800638863279099904102733591025980600797672234702640118512587912208279899508691385342293905462092719046809090653720109977510021786470009655202642237808202484082898717037186916509182403295195600912993543866896355254721749831046785091188274992009597307162689627086658866531369834605816609521578627826018319511700060094571030976507027729455503264889460503586655834403798918753246994022324443834879464062983500946184827875973797988971465890261392297781337161899197545066299464976446680668947814473731205616793517951327838814833724109001897800218098260922901676809576923539972232406719074806858004881733945500985974645163953497272858680869929531411920792664938241771068633231331199966976687466995500506386522594366339393866648366203395065111137343251322585798059538574478027965398633745439735343107716349748759832943371545627124334686539832734328297329730410434579540639513666615587502819585256688439243621886673068549748869732714949429145434932622451105796579812246603066505771127740178839411873724859083821196205590196516981246856482143577268116418121288834643446814252826386613360818676976891822262152644429280240889090827558798405440065258874478822470849764256847149241564554692209190921719964347239370873348847015510943496873636793336789924412951980157395101851973277122077703561215190444216074218125675917312020433603371345652263167535351388815676683507357516292411869129076336120537560934373863757907298328495980454561192562789940279653741276948816233893757364304685144481251671051598599722364256293716445863642877719694710963301163269223084472290481418630298027380212654626344710)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [270826244305052601908144226,696981373615975810048128034555024592480356,36159672096968040818790,11107099725436683003661732284338326161436911721,3486291835015143846480331155562,2525695110135119783458046683245,93912587309132961017588138003858495418781746800751,155536227834967902260285063816214685808,6302376009349751958496504460004955089270086756652865726577,745385576194891362805972570800458964591345206570985590,3783299521305122776650426034296,1306838495002627783661404677102453683693691,1328614575402279012297779834240805805697148,14118260696385844297372518647474307,1047161831863207647094492667354592042137012350110830187776507744811115230206052873733896317060,15603927252638453515517076223813776468183510679460152652185410676665209185876633888984,28383418785908579617857905329486270108167375157632964141852913758970489049,232516635248631418844562824771708685265109829286042085346583982032278032132320,414717170448712303257365547781297502981065696818519720487879911649,2139382854588531024339027536174,1241493646080764595533048503130544547866928,2139382855178916906694038694311,1904776276950855703775344170103617793467795761483413846108876843842807508300114372,1399406600569382589092942210967993635776968,748378731548112407474945139406019847091469864691968459,127827554267762040054556579643526510785746802569371704219252172631010731484355763230386641,1372167387914253315374179630913879448398292,4716004358291551525515107114736633158580319368495404543274410813188098038257399197543625091766560431658674687]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1763801603534605115281094465445749324136239517039307900135646429230444021310513549719364024513928470176137927881868271363061628003406413071795917011536990183237264079491959946012527039297724910165105474809973424641573282522426906035367967194649987640883512241718955616009404493314073466003575711314050978881817133362244318162392656408502695839187657062019525856459901904178626987715818057134955773647686630029851198979011235381949382052181079891218701277557832190024420626888524642056463942028456617998730258139270187409511870001166294667062273429254103849964886979726212465750240642392508667274776986299780510122089427299889299307716188291333939181318242615096352374472598136052551856029000126496538192086888052955291917149311776774877168014883494125175756206056836093353578212688281669699819493053053293739566960105374314846612024598714370430184182519126210594263939572467264544315652340710847521884142372242935694159147210036429057855807791011587439776436340336188259000128146114016690097761287177809934132490027312431017475479442540176835609094076073251091031907667854149918859013204935631646753940396509012115188404704888986541325833645275894919117784019858696793560126831882557806351041274284526615295403337526661102654626069032541805179012189887614141139042237578830680595259910663106778138299445032492519049862407400278294717873734657090408660403207449841185056361116771466630983330959206396236572225748344850678743099913708800627948080657209148116520387305278893876205306548699067259217810723041242192777946078825229998030001869531427501668474494138627148592323070412604984116787980447266312456373442219047043440009511346906950297598875433078645400602383695324901828070129890244734543664219382107829836855631364401555897755841295197137153897866431913127297986402629910428188161738310646597226274460436793952096725861309510963183865467877204307094575368948754324891341857638158167612426964869620396421977219993293149326947247848110616488262507405624107327673400542654258255525400878930762557831820615420154900229411243133298904086566257490572869381979487438914106354505855479937940463361700054012773166068864394996356435447578431641565984409475798381718948756007436924798200998819626389219363016461841246289745225886222513209755395331537549202841430566844385224028879289855194368385108964876016813945322772295455181727218491828601535651360880926487999600253116213493570808703335665688007120543849127178946843571182585850295528690352283834605983017010109615165111651321352472326981729281800524101065616242192614703975441155909178056520535871034528350892518531200966842085101155055988589179220788170149682608361244306384507900133758435190029045044919626841222390784123839052827133166222515345364117756058851589295713893787054557876658905058737929046847797981737375281517898950058436058076935574781196036124181117075720006022154109139149995821057339140152979682290572782004522316880042248000575174418976349055686799771809350269)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [394955044222401076792260710394986830821197564569704027143043099472,10348787244496317411541712676710126362160835410,28383378341061706897225039943852620310224298872903329642489282356342336511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 82375618495983297503128960379174848214154415431198254940918172484181245051472139065081951897666965262399207973316424009532972740962738906479913114482915328973726206467438894450923953099993261605210633922203869117908551034617078163754958899939025472482594594373250350522085682922481405991987782432809666661118850481408894922467596185041063232486219465940080026384348933795088324059318993096570870724902615541453918797876601857245231192033682144404691998481801400858532311216081281572253243371649106982236935986086588402645732517045755848464763498130805002092108572609727790574978390624724807740214997327631362487395505142179997208546695337461437437658307843282880947603052712043586408139927189411108385973417576272482752953707694851088881915847826421509909121004285270221219499691194289464647311285874637123098751156545931887000720477154760825676253601781418147056214230196171249634758195813171206867033928549211275129376877731549461869777846018039608152185540399185188525491663697621471491512414958154585614309461370119663626979181867682498562689666187392008885674600610794249281875392107293759752172279614662643087276959425521676429959792167863047376809659123310121463024873615721929318147013422567274073362886354726259744966106554948021188295131703160478586228844332004258896954499724743789378613726256819207745137388943545923781882690540562927686146900256163972338998967911157175120167725843127290821856404144011352383779088285823830859756975661322053923815412633182056731154377455915017228777066805016915777935122435777771298208596886317731463033805103683613149239722165073236296493466065341802116670884768535129623608104458447524757276745168161840897408735607045346027924560917507227778640147971022695859449710204178856726304923090315680677503681418615422708258016176282135468232258778953512270369354960685273406992703883525577535670444132650239949121984067214027636691140309742455741250057897079379321808828777293364751150591743815564462196006254218234379021745086576598093913358177095151928389123191591209198261107375318019890920091466149207629031557387907327746287543432917856806708029706806066408157203740537152674545427737311452320276165282795143778718045590312755482041706802645260805359747803267744265276556124322693435620903659014296099265023512875756220589473020271780512738512447472792031479878304467266304161646544416941811983591091496393969459493688709718536716581829479989627968648800504024567871666821228297108060241790770005668460037377282472445436436958444819443390965364654032925689838138777168189188925477570054851620118047080518442989456822228572004950027722019319325855359348093878901863964151769099311181202650663199942840780486752279561056362778207021772758485008497633692882151316623074760917068129225129785104521427738943348794490401055457994734451176758443682606445524601538132744324877470088738320807152930918860868868)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20690256603330464529974014958873620,232516966694163083626767588225872588909286497300878780550878247746937289616449,742390227874991561845996641198622026139389222843984998,15603949495576420581526866070013976355958557503126681602244885446472196850706990148768,9902565447515928530376790360684318397994577136,308310472894504720279776612,15603949495576421066819070115184062308302068822940492531753346939127570149478763507146,2297893587181972508024955383244,127827554267762041821093588578184043446031375987191452235373161126664910494169641251679714,1904778991159217548046288019131183482159414980846559501386634871035032012831239651,20447115340175244891023092877503972,70273941133789988253522971095412496639735541570695715506797794817683176540536975211345925634670898674,156201815111188912621449787167723367923,169495231408926528963781417668278169077,15603949495577525508048544887599216032919178427704876471281097636545191536427281591801,8578361954808348219950277690639761562340398211455332383072301301597796800340682998652091015015935]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1131468407103857798291911286058086139323344214731995556578671515199262661394693278683702108709035091110169132637960809098450752258011617557630274864532039334194403003448583167648112924231771255371147688771149358258940731046178499361959130995215881939127440304820369135985373577927028752955850652745656164549628215042193660698773916297132354684984617296525850010332011404096101218639353299907877529163568547882508962149798484944307389418351882787999907203872661093232221858004491228449563194130172179502672094405138460813102592567964370206863475566745208380380500529817756979067706964337347157427252909316387872417410143692152337138012168094340944437079885642260294627443454805213330893286720342342447536682538244885182017356737662614075623779804864189060171358413330392695078377329652116841808953387343900297886580393844331364345344372745076143466451501758787176579721463963023213368230738906327649643014216152543752543888997963155076426652084831040404720668936540738737467632868583825510826241681140974919600901733494202447008228467117446440274865899472200354017908724476082319859482903788057351729210193118817554098111277073796241240928254080072302767050447677759982266321279114906068613057030570412748328226330663461045488950412557149633178080823497687758094746055254964394352890845143268223999143769819207988669277185655425400217314977817968274505530417033161887160250595651907114283254191148913826024680647789300838238382179455016689897208444127009396461691704472927553886377905171822013215741061553550322335893438001888782871559645624172207277516069045037564431114602385527313619130915555045870500035775065089924837907604359365597806300106967366624794846673339608372207641682543292087926890800817545283147173281568071730745498806970074242861338913232085358836214393282365474231833117742001354493034219338186116789176746705759315947003632161919263336118475880087405207314990873655323228227708363435389320184188976963117767466393437904385751393366064965826476225411846693926106058004309406412134810836327102498709746341954926195998461984018422277643132173422236247844055706866423679390825265550014386146662730452078413210382609940199020013897797813897383165974200888413815419529415546363297861056157079631850967081362682818133152029226587046327472642094395715709442730977667960980966398556011165736631006054498634690302365784890324116890485764871867881363910838612100728848435054993970404304736850522652441065910751473882414902504769542776590851490084096412984792302929240865778451921586102979565567306926727615826813260716130363185878161411072316666128413684197034641101537684954544455899893728117641423539634750540669610957264414451377811653868810084826898601699135505996605355330408555407894386636312570593403036744681875057672640652547442836036794257484366291847764869586029132696058909682455724651799184894496345184031711851217239513246081721358256982882)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1263279692931679371526087973231215791353571,10385831803403281015463050269536117,422945294488315232616921593579877776282907130245087676789230055410,213358294609418352370946936880645222389,127827371697859298954565498107744593795460284519419959684967797777468063601342930773520375,162184396282626557808585133306368700412,15701113137996055842004103185320159365471154173,2297839181240643429182087475198,1388516235275715175861119491675667088224255]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13975734728683284563944633133922073921937799638209684343234544050485058930861298950257843862871471445797781394146392155561381017216461201662908776700372263100695305458344914678943052323852051547158804009130141360872686731977245488657846263677905510889411737548442307008669147109079237671110505985795710123210067732774196781868858948684234431406124534064930834857594881167100353746596238276621724015350836984363678983135400970273693684621215940439670484509276505888140556106039769824144372862773186397029537979792378190686185781314210954572572856804998541621178250438086900944346290260801131532083259140569804995052255802041816138281304213069438629856767768955533621711844452476111343351310192881768422607152297314985273851188244311133687227260073457808038672587281574307344157624563379115569373626759686627728825073320145563550992361045678414761109113389266192245452397272893251665496507320599054259237795456838527704120759556861857206305288694448437085216011619100845953002217400014998693541140800967632009230681823033900328665643413307240032075098350575669839492684256161931489127930520476498423132380209721195939892761734415139044605836457712039519814796291465523702475163036078614037293752495579998977554349613077798482930783463311255732313505786042936772782779552122014852482307286916286699591950729269849941855969236785058256439168181324329936112490823463843272565503183317441360107057937424431400521476585340340189849980657975468874183564072430394688928086583946390404004864115853393090789487919898113118724168159728188325413139751369534490399512602597449356925803564421668874623624123877766291064239702479705151263783753126682657153401525940085709813774315672161919015649175184337224572131609802693804772438864341084482144553425028446505813040282849536741005575902816214806716205324479077160674904202006231432587702568000105525523352219860130731093009288674600119778355536220430472552789102296665416876555333718678037837423756984246705097458555997407115816631637961882965584984972213910564035315115699384343286155168715564990868345581055069897701157525054038821573354338197350091267709772090190903409136832439029666044754683210411280861323853644258112139672463628846058432067128566105227889144511546279690807508936682464349041322061142934999483234984515799990680249613548645482594681017190621874689926410937297123075001868951391044455622365839894735253382425763087645376322109224840232410859165778641146154716727367517031916551448319343517906013924085365676905018946077527943227270146937468457339830763567562969231161583021018020617583893922613727674017677262191972661695621689601935668728299250714106105565938942248286304982751095721049539945639628596783195087013825394772601999871988428259080811698728911326692267837637352814624340681648310631883039841035835970561887043793820916530066940210713642052623618867783801793726672563795341428532474065805550773598160224)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [301058836564314606005334016,162184802089320901988724384529624281092,51629064268593168044003364543500069597637064500650729995677701,167502525319324692124102191981284438027,85080734143383199721626390246577942541,33832327020621847998572786104053775,36454045257665012641820,37634745028551598256179,308303831273901293109588021,631607277945756658586032111525663819477047,25962752096817538851017276697522267,11106952691549942772464813534637247167876247645,33751197348352005741411744967602318,4463001203636045512831629652362246544354636585918911426721,1904776270655681177296720416956300698043348711445972844408378996344828965799506092,33832327020622881016240913838125229,422945295272982881825030644654113156871215302917062211719591276933,51629064268593168044057811716293673862659561797496052953035143,51629064268593168044057811716293673862659561797496052953035145,6302376009349751958496504460004955088827346864694117708170,286549217377162081477210507,304684285785520988619190668,304677644146900954252751245,37192960029470448071054,19148397319340411172670671385145743,220049442140584374462460304,276870874195917603551457681,291377984175417137816809874,220050622912362271108116883,286543314004689945307263381,226095989880202763410223510,247856654092768162572808599,247856654020692976348836248,220049442140518403764793753,20203548091438476483287087406526875,470299003262314361202553248,484806113097689911299027361,494477519654606944696676770,479970409819231394600202659,66503989443240477922567903489661761440692805644708,4050759847946876227614725976489,14767268085887166732227342220276139,2525681811507499347058460340652,19148862829527208490652612269846957,1802636564730628477221088014766,3931917597239485893327519920559,154205377167163558754186943304868180400,1263279692931679371525645197321452721189299,1125538956567629840861919589501645916984472931685675452,120968835175922738574861149528799850943,14766604454508719723234773482746304,493268594699797807683547585,473925781585963740888248770,470299004127119853364130243,489641817240953920159429060,493268594771864198888239557,478761484936488648791765446,120969890019691753002775517363653259720,990985338392238099850286400444697523433930,3892303526461059251267859034571,14766644073426270429672445659197900,120969565312942190842306503468735181262,14766644087935446876937377002762703,2221589274785813811914119325791341119156688,921958351854942760653834000859758608357306031736959442,66504034169966749955236376101235030235320902889939,990987333207906293748267342599961986249172,2139948091284922185466076420490889805083093,990987333207916217820320559090857149247959,120970052179905570384733983768374129113,66503900294714168401767349681374536341367351947739,16771837421769348395795847921613321658751037917,120968835235348696458985766420009660894,66503989568481670779330828098283064041622219567585,2453564150900616970453489125110189630490060714145696543951129977958883,66504034180863762768205457563753539656785763217893,66504034180861103582364060694938586266909862179303,18599812482907747408255662489837161895642837481,169495880168697799431746239525861863914,15603927209211340204414733655730541234797398012615866409821005265375021038641412485611,120968835215541655535343843232401732082,3120134569044849093073909598640610340320536733098464738796312714593617652877144564,6302376009349751958496504460876473339555305725175748538869,6302376009349751958496504460876473339555305725175748538870,3050356800613450082207563690488,14318069404789543365324659080500817084430463481,8118168230980062943416963552396439263241875964,6302376009349751958496504460876473339555305725175748538877,160191284198203388173683507927637701119]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 620236208831157407649838195700852384766649037443927075071453009167223352987536712006054041101124886667252918366011245802556434946555137570471615134320849594245196293426829068120154585160193472283932689783664911111831959000112472774273439570440331574202704698731444378195677784904885386603380817566170759997282233666030922804797071471017103144145809585562266162971390533275048714733190467698681837180867630826034011658578102334301785367690496498144931827264699187197036762788263735685415257100897829796179951647067069048614733986249931141920272940085464506660866276542677046632501323549411689187618661416905796630540894723874269917943242874341815786878910389195121751721214919478901089085528081631799763205919273546130272302858034651512606181031938163452509988912521835920372247720584524906560132792146476357617936534569814602168250268820753953659368562399211885168494931300444025586187861427601091866238249757472647745075920510254142923909152631886548593371165181064972916667052242229770719027015697355593652647998135422295330776778872325817929458046534672377146616537117751617200531794359487748575478576788735626143220871930641615458102615437652311285926656535883149934620091787859272112337400707764507224459869667634021239056170090305412016620948081160258905304829451369536284786847095527361667043477439393285764652932965981720599319980707736298981669861887150935509555489788009591293499746277204829050146825627666411436021367218120777950580535628797202523256252161785986203594554346247901990025731278145568494940143997542998446616131248875367500158294330591114312360940325956206052157295633827411321854395711381757579131793274617980261328264443371760367677006586038757954279187783434719271210234869344578620593728509190045504104422767715828942026759656377715567532881187309251836556706938099771717506937993658730031755185668940989313760869598460077603630326934741668253295834384888113290029023810598464083159228016801253572031000910133587610783389540551889282371896343031483265150969220391822502185778143308284942418632209458331147089367362598166126678626338754357798621162001046688622630175479396453786558074166078548463424276426655995247351679219840648497562726301052535068444333879699106155439456414986418670885212856410733540573885932375780375104094362454906450029964614267365033630168187631611688753591075102875085829271987384293621477094784290064100915960466734035128546400565435499937604111242837295176279272085031546429475053337614405034298111697402655130141549914706884794204227929218194250938982681681131983834241579413261782395096340468049846119628414019547909543284600347150334731238715978412598982239696182534014315451149497620899750714138736141539792930670204179587916861467235919653169546325864693221140695507026291132287850305175534244180516201634430438175460961759947767361135424634145124983063986272603134413907068961233749764863817478883587115138899570717310538635090785247467734545198052785400513705210323704128308899892307054190816133333831536683761448907405645473712143285396933957035443192460862780713254155278302038695644979299395443528167087933177917896458741287880060435084239886517985324922419762446429365873274843670741460825736309788928734394054216589907732154820329541958978606614178)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [154205377167172021972793982269194121752,270826244899466171747709588,270826244899602522196095776,92084595040054586729189921534781527564351666402084,37189807122656219542312,6302376009349751958496504460876473339555305725175748539177,276876482852898336198144811,1238086333625758402057611096876,10142403264407387126731452153738029,34156647478486546852598143961936686,18986603561165494459923175422243631,8118151897426369965308600861989053247643235122,83085918475215906520521124225817162548,77100497796108037216498384104569221941,544800682545007297526189928144380521779198241329328952,8118168233639168328625679464291534553001800517,30505942512520507894598563736073030,301058541290275639657804616,20203617472902108736101687099798345,139216149118557624256108348452020772396419964187503,696981371100481597020858298937996603208560,3783299521305122719464814523250,85080734004733910303086432145050841972,33945864616760112264055,270826244305052593585828728,2525689066096335495486969787258,3464767852448278385594167806517975584794705723691189611125760678736767,36750364191114777015169,442483380261466877296325508,84776730019711450046369080299645670795119053157255,34536232493508948865928,304682366927719370751423370,29856974723799011426673701659521933,232516634601523581212978566523351389688214627561457293998407914900437790012302,120968023691335431973081610518054187919,5709682305021128614982271691762444252172268432,64482852036077279743779399959598304445371017484675544068895647,37635411622863194141603,37635807906652835492772,380875801885357555306873730302808879455440663729988207886435001311450083799975,308310325320554326405723048,165508845783011480840758178886415233962,301056475002663029939319723,304676167326363787934249900,301056917670477607735079854,291386101679666079012172720,169496124023136533399024161704805872564,19148892559436278196878197231662007,278086146560290304743388088,2109669875351194701127334179769,257528060955956384412414906,278084965896543815788606396,9318494846817440565058503511615762338346501804962118972355,2525681805752205270285135590341,3050424504739119251528302048199,37635519740046482912201,64482852036077279743779399959598195503019897432603339135103946,696981371668339543485387276937086462899149,301058836402145420894843854,10214901104206546072320518066953716938919588818,1355839158841039553412574696039812597232601,2139948091284922185465043528923551636567004,120969971050286500952529507466081678301,1248284633080503056007980851894418926554782517666165735,277158803983148142137307874912633795572,66504034169934845237864797028904559545702488650742,422945295885981098171386291466560141546039901808013714148610192375,281713513684343827327562744,8118168233638518934986795298204053383265694715,696981374021653712682104292167166415254525,263201909997676627767089608413869945855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 530478997849707367331987551174242382137527995148943548648349806188780448022648881796706350996778822309185450298174930030080261159373435469819557563713505084147476780942474008789587386777632946265994465282719542698019802882785903056783727106391505686559454640415047528574992514931529321371694293799053743160669162591635222363052127185415817391916900737611655295187611122659951116791267209876948410726518959979059719963245590357110097248112122827989036043890446930234902682207844923158367345904491303937139885741519782892289135038069690847666416846027193342422110481466271122522146659464810521607641871272527783860669652843593124955278923689414417934184536246528916279279986845068071488790763979133127422327705082641341708969537829903241519808679517548850922433725855499819740837032712312512761965660143738669498611791830534003247350841078094503502746676527162406486705027748028481871901804148270508984773888937093320696833347910486796319631073527858498381032459503295436747757244490548849379267717856310985529862576437906574453174120857527633554327769926066987834485127493084836122394318674729228133917469151595968746444615604066656437400357715960446911340707596508556629062558038676025948652883312528516677627399483716318910994567990764258726046420708700031033251751406679416079872306603113548929480598916063313542332136735245945966757093884125567626763620904996846216882090068923531460325720239965444744753930193411542933653001774006115960169946398024241036257681431553530943432877326025512006003642822653639568951820801455377978895996089934150668656980649656964109852897766855695744003209976641823360168703338107836588195059269274273272104015668362400808128064649076742652269743128231499508723560384723268963485124338061996718053798220808489951564040669373897829447305163315814524393639138264877840352597975819580962765278529959080453155120121577571990210688746978029300265000566590456402581039282195925982435225575514639278540338190458066609209275673105853685000066251986123787100018648903871591820252830210852490012356080354583688441057452199495961992007693499438998943155724740754127674498458708279741358575333815927869652282180139173080483192184441044599409990247769182154363736948592327279778387850275807101907314102024708538097085507592949764099469683787001168951541069779780872805237517480256831607846592930132941030303207195642420746237544674990751960603747946786723618154534640774067223446306944417509194950020888006335908959917846823396793558193013086150897054671317551219386885744477374843682472864288809283552968287556069685271517336739073997048457508957289861709268880240055121143478641882389802376966095277135550926921477622339404184825861629414460603273799070204241851862467067220191259808227222051171422196918254360220721018173361308502638671967504540101957061455650058372786030390285248955251798533627867842575713133152184211939857720845437137929174768398889402581630464877184164375373609809285209849462727722651113064974278339151742048953532436694583440564992544674558934863788723167487813263680103137744214694540103606339698348563962013167007978069191391041793270928001474)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [220050179884031031415354380,84416120086082913803378940003683939342,3763492480381408793662777603089,165503652743293401805607722980340020244,122303742939724106243432799316817097749,310731571484855546544862230,3773381491076774974134493000727,156864887844041243753235752620102399003,264782796915679820830585885,10214977356039682403246785124822531138198909995,14766604454508719723276563782972460,1176157437789970536587089222273647555327023,158852887820327647499067602727437513776,169496773020628554313655376248609387571,165507465984886759409942391660425720884,310731423965038532850398273,304684285785520988621419586,37192905966452840248387,19311191453972049853297000881796164,220050622804150535725659205,301056917093988252828513350,310731571052509982317294664,220050622912362286677701705,310730685608794444258817099,272039155648322223843521612,37192905966481296634958,133602343232505825943019204011506742352,286549217611349277670061137,422945295885981098171386198909753012270134968273228752738025649235,66504034169956113291504976131787874840337967789142,6302385010738782305334541168678587005764248379208521135232,8118151897425477182714578028679328756516304001,8118162789121297702555032726841194336991360132,1248212286340958353343242181514876960581823228680254598,376863332815102517426299770342519497722183368787468405378068034718,499305107032317927720137890,66504034169934845237864797028904559545702220215459,3723869935610359491758892266660,25962752021863400093072133259572389,3723878399419406489255348450470,544801047920280480084008764471606270692048633898775719,2270484921986283377456833683484188441621672,71513205955761099663820482405730296589416803150506504219178158,6302376029811220906936108563062067021842348016383642482035,139589106786703696847567753974635011723571139425652,1747841783264321421949633251660514817946998,127827554267748471000072858682020244171461138540883604557347444189039514259491951142155733,6302385010738782305334540924388442950273395295964323821015,6899533748005487106729542629751032322619575061440582101423745890959932162530116481161045454704431552000701951]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 7253372585946416625291870104386245831206865561791424708920977946652759137594484908152985314857209996071568657314868158474341080978191448221106284196641236622592969232795299723622542672652238413552934408304173379567848807422292237462288853737074371389451093477183113100265385059908318432588442815214787603568257612870057138343256224593927342132059534680301261365208947781288365400158424465537520386447577061965881836820023523022011878419109718009373833877613827890474801009821142149866602350528621257938892522775249428879512789301495195893994274575117126781930985410946028257716439830561388361258830228073116702968458919466618079328467789319008973831642315938295005835867340750496805547373699074124401693574432632031671510788324275372601264736996084824361560603112760746524820935035076878024055439042015623674060342089083675326485396438456369780652851689631850113017848540440388462007376937884137150216616658755966019481806035178635918527721315680302095708300618010822799067538416640256876845538417051586896028364511929541392140434869915763234865057661803835853113264051853107260018715979705673362207618665412914873407141686614097053325871114699037769526296064137282597728262629595967806820212188350467359963468763878927519754983859379084150153411200000311670240181287184993667870142571722883304075011758553752427113217903821563275375520438362192039658414528473715200964375206195603542324731709501914506221356251055585731296226277137494459168857100050265072002318414596985718259491859994227017360044968435794874904377294498696163829248299484843360259110985184736002282236935883060597099462950194937677812497861931263133774309572338382855198873930914430762457391487767339056274428764718438496556477185498543799838364183906066948535905108453802344232167301676056248514721240483807317592663150233443407910072041161999193208185787473984629533005337796982920914122662988195234389661532896511915688407898455526117572507056735790613020246772837990032468153198362790701289233794262835583386078694537749921594796079987097784840972511126100475988501768615911819662566297780593746109208970190682699361599070107029872746541496356283120504551809493607293170684128220689429386233108156328409667625720402835287825906607588209987244149847915330955933363457939617396449808334783781692950433152751319698552255988516858503786829821787844158567655870080904113079460308739060076948274343157272214410481986973785940180567961320780988591017052079415749698480118175668224130812028112693530761782326021249581628628172815760527272297831954525381681722448910155448758931391725878648919106758073579439808531347932414190806796393052937157319888817034514370987797617107759538932964551101435892341289838545635402249454290749838018870437190001892718569155830406144677309519663751306556462490329299548860908998780381815851058904323526645190846752229961684423425935531241739386670873334115676215970825353864262970570791151890363931962551399292161024067547137106121497694644056533155769057674737995669051810730227846539595476210248315468165554439002416344486674654385830785932557562360718415310872582293252)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [17769272707754566859506639387178566,769333011451565052116224189788225818934843690217027569,304676166173327931165292530,2453605289117544157904989954098588879802764868670710611958993454610431]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18346258641321165121901206232607413900706706597480185555719035004706614262941918694573475124674212292305025398526548497693319956821713795775019729566073755773106662453902797151062024339268263932464791361050623713713513506672374493494465939134143774485319302422181070766826237997062976941589096741586297718804926874514261072501987038671138959276915523359793221509519253418621013359471999171558820915663254868676262511531516642953813397897821225607704830834924825981786499745379982217003614219761634144638912638162124418915194093408953881314626796272238041902121412108624272147500023572160032284119506316111662744238787902427923825105765369735000526291416893746472913728453034936242043482715949061053581158679915726493277566474863280601993775799360271999163387089167190135206763830094712703738224474578655444184250789717327983426464974055708730233795304894571141949934917084427237944909829851840254542034563594481489387393932008958002385364406195571419979591355225919072088966632289851121264370340659325381481096296727158030214008322652396169748377719185766576170441150557170700511143991027166263308659301484087670986656583325594465554573823636076470718191994777335859206611472193704228206856972542749289538707682055912905918858129957823707412058001061998402938983437117604440285508565930504512996962053978555038328692259060989928626583610789008245620972751931569293223653063438352533743901614450527283848567224870844420081811957706973112031679381331819477892450775119346345569433331208308289487447849304427384154355744676296632985837572804463060199522727306332941306954996437045006375831899101610433580029186191924672769040986615677682273512043723525564217267233991757062499404726285067989784067015808971458430153665115003976988125085522880633586570110795267907712445069159980787933514699493105458684607992076060776308018395538793469847900928265334143055143109151883374047269434465576915416750248987668239555284587503694993029396998045473935665126162196947380144552737523242355525645018095751472889699471727421308152923092828240089751025754538438647715626336696576787836347700117245989891656414383787463074746642928050106679793044765855683889749906854990572843529749773579791856513319140667782448161669867045479696577627012226831598248318471524330900566131608421488377319080512424306820345261561684738066818926767735330514102060030090486774489354415364479692283840935805939967267755621445666294448874977973961630251161491373681845905629610358555365927159074413656553024153764468171207622300027685702030125152532460887292757910128930618238894260901886123697367120666323098769807825363156775772743058650954067869161388985217249249666149392811204903816265609516547957609711260655339042591343730965429755370360637753344290710895256288069635171410113249974)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769333008953827143370911039446393128388545043019774353,769333008953827143370911653473115684988308345632766403,2069065679181695761626131527064947941882310,127827554267770179035183025560545940084626801246524568278532584622075872786634189554235903]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 41247461447272348215334627355926869104800669850259974703434281734419284421392885853820303188479694667296323102754232962800527686720691533141794767436491308206258209533093254499245846379271168116288333360102389502554607807647164211880676547283495721834721565494551769035465273959004061223795840902882466288385871094807734631367223164005082030286833011979217484887845068540689019761527625625604182510337790661910062437069270767455665569148625922398543397801072406451919187730383013839809624684012797110452476019553988401966473532832591503923649714737148415740893814444986115888266105700805512702090564632576113979483367733506494693056502614742137584048807107348965810450399531562413341254551081685762164765859664181248989574618334038491354547349843021451371432660929492288875477028648123702777697164942499869229567968554036409309162510460529255393137787967997604227467652587263066755478489708829912206810066567072740741201679532863788642597139324969495945261169041470485349013305347739646840949843289619903851662353942222267524060849912799429007256577335340692084488057766979747215850372390672463684423418684421369565408395563457285107610231049784877128789664094974218073986217859199973880791714536891389100638316149541806536075752184378205218318531649503319398383978323655472835664307193005900638591999034558938774803207261826662368419612856511408836981963735196333941173130197228213309103484350620534845348585750011943429768362288075711240742062164101971625828884163490096825569080077158430325338810837367856428857559641514669553331652739679087709543832717263941530750588105823211229310703974331092467855632258452933138430657266679603650028709670293662590436466878336376380354651174507988826753294292726523569958047265433310020466285907801593800642670290068285030364436925272661451070921748882520072552404074210769749335084338484813311726031351056815473750850171599212377417273674145515232334995161107327005752772117325951270052851795781925294043270564637020912474224084011591682881427882034800630592772859578619808318647332947065809864001947302728444480259332293607926795774253241203935666208217315816559876962221188561423232913949399087872674542247784859955430746663060070503040046260216562489903809046968316875777487839171310897752021387116391054683526918750351395717565059100604429296871189810609141401732364165635615559190677260014498425554930267353108103553519456125065103445479579530405884410014547894886751398606318052536016607603144030160914291828419126828368307387744162144386741149555136249824390533287295663181051259706981687960339599264442755979121514499228224951068696130935842394546322446608290153713751978739566619659893933045946247729518735782298543928869730708155547467450240649584932254173401651611211671652946734687757417158087650495989658)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93912720819558977462269413994921036180241240734273]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 66 s21 14848 (Replay.Compact.unpack 66 14848 56728985799476377231925186002829602827958520051106016483473694546916555719787128746115605820165027613639856964984141955713267498607739947418387632962600319326949490467026930106640775108623473083554693648456565120195435158149446675615707691453175011896383341825917834071801628038542363583100653057593961614958441502998766556056093515954704570260128125)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 238821184051964653067399920793601164007830105963614811595483692586345661726720 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))) 14913
  rw [show get s22 14913 = 238821184051964653067399920793601164007830105963614811595483692586345661726720 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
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
  have bit8 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 27 = false := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (238821184051964653067399920793601164007830105963614811595483692586345661726720 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=54 ∨ i=58 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=252 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (238821184051964653067399920793601164007830105963614811595483692586345661726720 : Nat) < 2^k := lt_of_lt_of_le (show (238821184051964653067399920793601164007830105963614811595483692586345661726720 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (238821184051964653067399920793601164007830105963614811595483692586345661726720 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=54 ∨ i.val=58 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=252 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
