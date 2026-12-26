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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348965891))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20341569134595))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 39033266823171))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794))) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))) (.fork (.fork (leaf 1237015) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 118208171548823))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107194376) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (leaf 1269787) (.fork (leaf 50029859676187) (leaf 85232590957989897410068490))))) (.fork (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (leaf 120409073868947) (.fork (leaf 8043492070650799079562) (leaf 51129237069845)))) (.fork (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))) (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 8265006124671624773776) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 54428308889603))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 8338730055520019054755))) (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528894275619)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552483) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (leaf 6641602578041397330052) (.fork (leaf 96218610196643) (leaf 127005338443943)))) (.fork (.fork (leaf 8486322024707295297670) (.fork (leaf 97318121824421) (leaf 128104984289445))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (leaf 25841543503907) (.fork (leaf 58827026571307) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 96218878664867) (.fork (leaf 102816082665643) (leaf 129204361732267))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 6862972516324592599178) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266))) (.fork (leaf 1417261) (.fork (leaf 26941055082509) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390292645) (leaf 97318390292621)) (.fork (leaf 95119232770189) (leaf 130303739125925))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375))) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 62125695688749) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62125695688721) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 62126769446929) (leaf 97318524526761))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 1466419) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 29140480991253))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 136901614182553) (leaf 9150449853405433594024))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105016045559987) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 139100906021037) (.fork (leaf 7084401006900703232156) (leaf 1564735))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 69823216607263) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588483047582) (leaf 35738356162593))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (leaf 1613893) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (leaf 198) (.fork (leaf 5839069255) (leaf 6912811079)))) (.fork (.fork (leaf 4899528711) (.fork (leaf 6912925767) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 15503777927))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 48933166964805))) (.fork (leaf 57729259987013) (.fork (leaf 57730333745223) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 119310502125765) (leaf 128107132035271))) (.fork (leaf 128107668906183) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 100344827939109294114897932))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 123709085556881))) (.fork (leaf 132505178579089) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 8855446076609906966728) (leaf 102157552558725185994768402))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 1744981))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933972369429) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 122610110881991))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 118211661586583)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 9150593986187843141784) (.fork (leaf 1794139) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555816989) (leaf 53332555767837))) (.fork (leaf 53332555702301) (.fork (leaf 51132995575837) (leaf 105181121531399715726983244)))) (.fork (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 139103322218709))) (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 9371954918370892693662) (leaf 1843297))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416))) (.fork (leaf 141302345490649) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 1876069) (leaf 59930430971941))) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 125909316706469) (.fork (leaf 128108474179749) (leaf 130307497435301)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))) (.fork (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 108807456308923179341512744) (leaf 132506789404901))) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 136904835670185))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 62129722712165) (.fork (leaf 62129722712109) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 139104127639781))))) (.fork (.fork (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 139104396091565))) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 132507192090799) (leaf 132507192058031))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407411994799) (.fork (leaf 140203773485231) (leaf 9372026984762366017742))) (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 62129454063665))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419314385))) (.fork (leaf 8892402629997261095088) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))) (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662515) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 64329148571733))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229)))) (.fork (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 136905775538407))) (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956300009) (leaf 141303956299993))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956185305) (.fork (leaf 9187586568371679461560) (leaf 2056315))) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))) (.fork (.fork (.fork (leaf 141304224719069) (.fork (leaf 141304224719037) (leaf 141304224653533))) (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304359002361))))) (.fork (.fork (.fork (leaf 141304359002353) (.fork (leaf 141304359002337) (leaf 141304358904033))) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305)))) (.fork (.fork (leaf 9482770504547611443392) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443))) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178761))))) (.fork (.fork (.fork (leaf 3211529) (.fork (leaf 3227913) (leaf 3162383))) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3326223)))) (.fork (.fork (leaf 3457297) (.fork (leaf 3211543) (leaf 3227927))) (.fork (.fork (leaf 3277079) (leaf 3424537)) (.fork (leaf 3522841) (leaf 3244315))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3473693))) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (leaf 3178789) (.fork (leaf 3195179) (leaf 3309867))) (.fork (leaf 3391789) (.fork (leaf 3506477) (leaf 3359023))))) (.fork (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3506485))) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (leaf 3440961) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3227973))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3195211)))) (.fork (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3457357))) (.fork (.fork (leaf 3490125) (leaf 3195219)) (.fork (leaf 3391829) (leaf 3490133))))) (.fork (.fork (.fork (leaf 3539285) (.fork (leaf 3178841) (leaf 3211609))) (.fork (leaf 3227993) (.fork (leaf 3539291) (leaf 3342685)))) (.fork (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3318163))) (.fork (.fork (leaf 3342687) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (leaf 3211625) (.fork (leaf 3309929) (leaf 3457393)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3391859) (leaf 3252619))) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))))) (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3416479) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138823) (leaf 10200743943)) (.fork (leaf 10604306462) (leaf 11678048302))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 12482723847))) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (leaf 15033491552) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (leaf 16107233392) (.fork (leaf 10604339230) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 647179))) (.fork (leaf 14228217940) (.fork (leaf 15033524320) (leaf 16107266160)))) (.fork (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 100065222246416) (leaf 102264245534736)) (.fork (leaf 123154966773776) (leaf 131951059927056))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201194520))) (.fork (leaf 123155503644696) (.fork (leaf 131951596797976) (leaf 136349643374616)))) (.fork (.fork (leaf 92369580261406) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (leaf 100066161770526) (.fork (leaf 102265185058846) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 123155906297886) (.fork (leaf 131951999451166) (leaf 139648580960286))) (.fork (leaf 100066832859176) (.fork (leaf 102265856147496) (leaf 100067101294636)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 102266258800686) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 102266795671606))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12214460470) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386))))) (.fork (.fork (.fork (leaf 14227767375) (.fork (leaf 15033172047) (leaf 16107044943))) (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 139654083887216))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 23] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [23, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 24] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 43, 63] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [51, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),⟨(m.upC 61 1 [63, 57, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 3 2 (by decide)),(m.bitC 6 0 (by decide))⟩⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 4 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 37 3 (by decide))⟩⟩,⟨⟨(m.bitC 37 4 (by decide)),(m.bitC 40 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨(m.bitC 43 2 (by decide)),⟨(m.bitC 44 5 (by decide)),(m.bitC 45 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨(m.bitC 51 1 (by decide)),⟨(m.bitC 51 4 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨(m.pairC 14 0 26 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨(m.pairC 19 0 26 0 (by decide)),⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 26 0 38 0 (by decide)),⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395867648,36243148801,37316890626,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81366276542474,81367350284299,151736094461964,81369497767949,151742536912910,310099059052559,327691245096976,362875617185809,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,59379265671192,59379802542105,332092513292314,340888606314523,340889143185437,94567933251615,217713235562528,376077273894945,376077810765858,23356280867,27651248164,19596021797,27651706918,27649085479,62015180841,62015639594,62013018155,195732667797549,230917039886382,230921334984751,195732665831472,230917037920305,477242008440882,512428528144435,398961164933269543421546550,58794086455,63089053752,55033827385,63089512506,63086891067,34536232497912903700541,204530908565566,169343313154111,239718501879872,204529832726593,486040249208898,459650894303299,486039175204932,486039173369925,521223545458758,21745864776,25503961162,29798928460,21206896718,408630210234900743977504847,208931102888016,195736424386641,208930563919954,490440443531347,477245765029973,472846644777046,543216462696536,208931637792857,486042931925082,244119770468444,512434434576477,525629111111774,512434432610399,525628572143712,525630184984673,521231599505506,525629647851619,525629646016612,31947657317,33021399142,31409672295,31408623720,33021464681,31947067498,31946543211,31945494636,33020809325,33019236462,26576785519,22281818224,3664450022650534889795930886257,66311590002,67385331827,65774129268,65772556405,66311000182,66310475895,66309427320,67384742009,67384217722,67383169147,60941766780,60940718205,56645750910,302267762492004626020765823,266113224183936,266113223659649,266113222611074,257312835670147,257312834621572,257308539654277,556419732115590,547622564827271,547622564302984,556418657849481,556418657325194,538822176313483,279308438048908,266113761120397,266113760596110,279307900653711,279307900129424,547623101763729,547623101239442,279308974526613,279308974002326,560818852565143,556420268658840,556420268134553,556420267085978,560818313597083,552017925607580,552013630640285,25962752060549764190503218990452895,3723878398533908715133967536289,33945864616760112255140,3723878398533908730519345598629,2525699939344351588941450088615,2047355393945470920762701143535250233823411,3367337155829698736959615799476,1851340786573205404646491160354512563736757,30506011840789485172599468301488313,311907879299243541086212289,23909610725211147210946,2416152772,4026765510,6174249159,36780085449,38390698187,40538181837,44833149135,3490025681,4026896595,7248122069,11543089367,37853958361,38390829275,41612054749,45907022047,116561923903712,116561923379425,411265404080354,411265403556067,391704363136410020340699364,391706724319651455163306213,391706724463766643239162086,33650536567599693697255,394124871286943072905269480,33945864629959086248169,472847183614186,481643276636395,468448598135020,508035851194605,516831944216814,503637265715439,2525699939344351588937154498800,25962752079892577304348280902127858,25962752079897299832976133247766772,11463971552268267964139768915738638852064973063,1053637457795088812053572520248404266947987855285063951,101210296593,3060342537476908874384986083602,10299139368726573906892299095423480037358643343636952944928,2525699946428766109927489311010,1677082984009473337116014682266613420593447,162184964318841223402590282531223572778,3050428136091370625695794991403,37635807919851809476911,305892768649057683332469044,2079965361398734984301899256118,111947714871,276877515834522271064723794,51629088899282090330731331624606808498557731363752441962992063,86177911235,110876398022,51629088920237832137621327373924736375216080179702768520008175,1018639349365807364569227420912783985073738017818387317257988129489534054987214759253577994751]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3243382850695639668341887659298350785604737661243649396322383023145102969368445027224597860361377660865438498921909306645682146894954203639576919069681611573108589322553226579160110416383891024467899539692228216833005464988145795052491872855754983385676763765243758416540406704471434670825282832467304558571069858346708568096252545008335952479068239858239435749702955144771114301379241690833923187760537940293535102706004898633019886046940003242623328094031230821991481629553595892551843155324441741785301539415166795911795210304920822796532721304791585328849707916496506859512142246056877678601820745762521357615615793170755382355655657195615412156649147711106585011067284022036130371665759908861936039742412042414989144125439069381071170954755104096776809253189977399634262241124536863443223639629665026304626793636580775888159894540592972701038266545981351525432636167958819812575175600019300325331895837051037558105172658635070925330042205078353509735346926521154396184516726188744742475908149058272208464719609584946808138870803622651593891754527125274673145181812579403482986408198530806286385682915314093086472792298814131047722251544013435856023411522160341902396889101567645585447714838327774265911106471026296912980158724629717430866714867809194751079289921268500129459763038672067460519218128935994365606980086935034180862305386922412880487390925270209267640342436926204563247504298618803931543901544994917030114614270591883044056591576609580152945428086669108669191177075072923231943528073625640187322324360051128550126673602076675270230580456820350452956978478573092304979893909632617415310800306456623169787535434051471168933323404809933230055191194478306327990092243953270031897694147702020943399212767414441452060229783558117748282056097520065153327513860138507045606177140031961535277850396345129390302047030922970526802139170364755685801441038660753054829967243881957676037172821416121926080289962839645064085680073481289434407390551031829502435803125056421130650299207712488097251738282446055320036363711138075698436914449487214562479602088081894343095461337932556253164808313322294234324379604151014521330102918116862356931451356485473052346139894864298729845995029829640104103255083027338730210218998590278386357623235404725870458190935363686558329746216846840277501726412671448272836519416228748796504524238347641767043314843159007368212481380879769610901264159526292279720446089439580230089129715797687413672180302063257383737201039399094235293790732661692328347097200214285122057787187342956083443335000221930366919450066173404746467940641184281170915106071454769961386007717921634347734003290862115450592661989668847588302984744405646596544831921812657584130039009011604056937541146884709908178658205316247487586030527436684191441508063336964866368606455025093943341946581702782393933114370313945420293011107118319000858688186467357111085989837154558292545603211148801722830541843776015424558456723420581925685807074997205840587654217513538177120636824884916895940048093273880065274698832034853945568182367266676302888210701987274953528406152464471781581898047228347973332278043706464049948820664586388430549804223701923466791355992042524560496100463067386501324435380480765636822297663221271984184025675299636342672603258608260456161847313517955249752540023739779700997918467634021718945226105875336143958846480754991796468540147878776262093943059476217796492540024830150605043220805253149227944314203708292047659473401049488008594704666480322129294928305185077003210684748623879292243870983857786699763963557669348299296645503413050048614628553095902071565325305336277056822847510176152560422828876199529098192475364316015370545659906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696978715322273227600487835345310192898594,1399406601705811616492400286812954677154339,20203726429766389912307142815322667,29856974723800339790458176694391346,27599554015103870439988,461828554846755158853521976,17039446328262478808116511819330506884756673081,473913975381508598435877528,494455678061052546466845494,2297839181240535331792960918344,23041778044314926414897535674815306,2367220645020199975997378335595,295012731600610359648588698,2169130895921137032381904655259,2060145022143449308805405741980,117296390357397353511685126152612004619517305623454,2139382855178826834701491671969,422945496262918883989797132584710322665142279053504474921833501628,1904777181687034805805644072924556059195258472210486287834785819075527284316083199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 65994434366504970167474235377244926757464831661454143629443436826385819381903486070929617939531718812071726485671949248204436419907542643832359032149335286294030550972421123211530441537382432782235214570739497951037860635214364858105034223050903603960573970868213039731335875402952686189207365738522939808114990532287045449234117167178804533083698535713119314567658067578921348662409410505732177501298701625148195323265738081397054111287849316034856760566828214750502082844970366679579064395571037056316349201098298824107138930054785251327680918849411514733565638399082886735242613808164256036702733761599459642942739528518822045910489192291378585484739746645399950402205107169760308318236866644672716783485142223495903055648172691874690178170285435077929869288492298061742718857798288974626291431530157762233537911476494144744886751867225698468550232639991148411922511893880446124074653371832424063187005599545600730888334928173852723717582447988781758210018895610491153772292375982354680778094516666083411862357715416240372108317863128721963721340380914464675364319876704960090751106854744790591932789149475655288268557658022042800529913047392919965624649098839887288169539402444062157708214281278656518784678578176095577409322691862554644777774285561728294052471865519682252320262803411009513755694320034627236592120638998018298334558496919836547952563768110956674516288334955762664168825588685889026853176036620536021156653527157680373680295733355962892477717292618510910321307836362294561560378498390613518073674499166851634308646836744085072864504177685507155005150751533243985129350232962834858401557825941334740984588489010680970322136425622021915358320877541897853922072900416443183548188439354011235966571625031669523484072919945712802151720526503152100986997030840348302217513906578307186366573841032492128508416425343601209733077114836305271839189504932298511699758745029347755791104197518726374776333814030236432800498269763998484472908466661898899486053391744545145493130987014532402261214741824479624209046462650591053575881268861233550488238599280280198602925218534117217052774809768198600393639933310613451967419584889755745152725987144181923909844060183035867690861725461515453977468252276448581740287157139370270886240253703679982072595781381008888675997131415984491198217223806428227667200054516133069067550676408358345175193014604922681052637904538927556172729817108229927640738987870312585484959594944697307002703560736203127949570740321527703079455988391768877894574670362767180136361341925807794615042059079068386823962599164772307958923972041527031417614299707426022977671180281783736456343669315181763009211454927199672252453417775632975943580772725385097465118766072064315520693100372119619720084027460978912010118614457612544646663016426275294200785654750793240992692497851335649471039730091069)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [113021457414,116243076113,301056917940763964056212649,24989077512599129068293972283921582,51629088899279897141676705369612621957763259015998946350634278,2416744296976998214624686019880,85080409585215455019622469322819802415,36750364204313751000369,461828554846805749273662771,295010370147117758516139317,85080409585223917500413821525277938998,278084965896596592349353272,2416750342639168027681126225210,113023685947,301057360662582140735722813,2466273990020326973536880858431,1862087914042038434918423729474,478750269027835068952155459,484784271504135513069196613,2198811231504886504404969624903,3783299521305122794240196154696,3644777174263631533926868587850,470277161668759962972722507,67797605706495997883648211980384343375,1350384004144521827870069290032077545411921,3723877189608053071708579173715,111948764500,301056475002715806500066646,284130628156466261864093015,284125610047548079492994393,3723878399419406515654096590170,2357267556681259363553881134427,1881880445346907620353327535452,301049833544228748418880862,1733320387077744279796490442080,297430878405763610013013345,1733320387077744297390018794851,25962752060549764298616001279202660,3179170265135377921183987668325,301058836456188620449813863,24989077542822864908519858592585064,70456386216624323759461067773664433516,111946929517,86177125742,372358007887384040822150512,43204940494870398008804077117526119794,115170383219,461828554846790351815906677,3050356800613450082208637425016,30992789678531565930457468298040698,30506011840789780536677421177148796,479948568225676996370371966,30506011848043778176238361639556481,101210690946,70457359891139638563532955323616925061,110873777542,696975387951878086046353748768250269406599,631607277945756658586032111525664624612745,301058836672297609680688522,4248764971648702732978275489163,3783299521304960605267365434765,114097165710,115168155023,3723877189608053071699988223379,29856974740725743914825768682165653,115169990038,25962752021863695313052498836362648,25962752060549764298616000473765274,102821303707,696982703330828645146361929322973008729503,2416739461273719756106645018016,25962752089563983969367094224262564,25962752021863695313034906650449317,25962752096817538850997489246410151,111947453864,162184964378319173067663356096038966699,3179141250915274771736566306220,114094020013,113020540334,86176994735,110873253296,461828554846790343225611697,249922448552422044946299815446302037429,29856974723799011120428926998320567,372366714822651027402134968,116241765817,29856974740725743914863152077510074,30506011840787714231125196656088507,5397335743342004957008384139956039195459458492,23041728506159402222755220095014333,25962752021863695313052503131985342,305895129976429694563030467,2505873560773080489071719683526,34831632655246777521608,3050424501049698372594478257610,111949288907,3733767407458171298338078070220,189424401348636873194902144500269454802,301057360662648111433389523,489630011036498777707058645,84415795448678549124482310457865508311,3466348180898822679940456748505,696973397761173752458366480077895551161820,30992789678531565876407676504610269,84415795448678549124518348053125010910,454574999821002989960435168,3654553748068777187027413112289,85080896283817780883480220993607144932,3793203032468739769020022003173,23909826915584906827239,37487062844420294120936,26861378024972473800170,307094017812561587560486379,168831428945065226755993838388822873584,33059484033738884519410,32321614270791040505332,25962752021863695313034906650056181,696970071039894946381681397786508253992438,302259497323733320948094455,25962752079892577412450068075025912,270826244341085788651361785,436437274973455094019986938,470287197922664710911759868,3723878398533872701722326570493,25962752021863695313052498836493822,249915471938316951766028972818897245695]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 599419927623977727833564507091117961479337240801454860896746321984012553665167829592976088508134123980124002822793595807180886565446272409026498285450655340465478075192450984755411778126571081033028120888382030941521029344052746055581126494460362429721224426486856770687948956758613498898457779255940232426160154954742655407124371782000149402871327614177549489584179679348866388117429210928535506297147646186644742567847665272583743814146052308140099629078019375969073766130269369902318470073196844569960711628186393357920103323938098114386858993399224386831903924056048488033590560883898667755590228702889357176057955695030203588715612321786110595675589642376923315796962195450673705647056861606947930588283191358690395251147612590155099851352246032155074691519724813572524635782270030230188355974959930658400302755600187513618554607753526034343158799142915236013046071066823275760386161207110234207331373183266967051315889700903820821761369681876867846084033794280917218310771143614442336496280776429430282057845372213314753142876988002254435887315101025456334902557696069449150816919321459337760363930530098631597459524460411841594661252307580359531260627538695029901770954164581435108537119161230445284251180160719060941965379866436385576734703667774161144319807692759184680425394832614771837180952357078806493674510865317001769750042276300648708418107860026658350396424732328591927778198753259579175206921579275849884161091974858705426520093424949972739280176248933971004022333983837261522989631254608283439535083392969545796110987539173979294660134200999735252279265147697624303839182175336065013362354137565449686862328090451228680989189855182120420006360674450871700527595411577896021502850312697857732888174327980116677507180640995827261693472405808415725449124118485461361667652449587271704597637617909437529839306637626632591680588358263110037048034193683346650995496442857802854887090086830107355524995232999327128114800246650015870610549080471061741144535765260071075290451926290982432869451471910416487083440102659758558790624597539083991719188774162314441133741205847909141045483202297687366419713515073569160631595441842928665693603613119583964235961344086073629126722212709814370886634669444335383917858952177872415474661296926251014512100902599670792886319809668973380784100485834099997506319570940238936581423942465072781021889780264883695730941945392055591701993340263545417458350872022150314759976099599460823977508036320643979398818517721631881358887985693643133962042744740308556857481672121609045625555665642697257217977630546906288143658026619470705362406307339336063613012768314246985541020612094909536935496410213826403239989104255755863280418338550031872736045420847269593269899190864682450708491063122569653270201277650943762471989827457917220922941248196952747712855332269383829497565737542142908220925299525066527707447618480599901548113644478801787102836837092189711557322001315798654116086290203102154225649492674089488887637241646756872990277971328095487104574134804457008817792495828541926969363205629366479873220910254353188788856351915935523176327728930014470499611456362610726071415505095038343227832977110740578661789878422947365081377696028782825802719863976144302003889680448380484854264178064458137446868768615377973976078887845919875269631542152189365461149609010259429092)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [301058983453612274676864515,278084522940498861035820548,2377115705658155273133265458693,2387030107042288224993598445066,30108185147923100734987,33945288098829181195789,30107896891158669956625,30108185147923906336274,31584104822205691008531,340930363831959589640279572,360275538129070279925765653,336094070185633119124133398,319167042423477278177629719,319167042423459685991585304,423138205676134613663028761,308303831273901293110203931,253902021312832249476519452,3723878398533908715125376587293,493256788495342665231177246,493257378863210619048629791,4278468278593876283036271449632,4209126711137056274081923864098,4248740792394188442878695839268,4129915477421837873158001595942,113023030823,104430278184,105504937513,475112864947218479671547435,475123491568991181428037165,475121130313705348586346031,106577565232,106578023985,106579531314,106580186675,489619974782594029768021557,109798987318,282920816586825336115369527,282920816586825333967885880,282920816586825330209789497,282920816586825338262853178,282920816586825332357273147,282920816586825332894144060,282920816586825340410336829,282920816586825330746660414,34536232493508948858431,2317687329479273195238503945792,2377127796244516953130891155010,30255578934535570724419,34682797512225863112260,4863988760683451975,26861594224145819440714,26861305962983342151245,26861594193359493862992,2080038451905889861829583647234448985888343,278084522940498869894190683,220046932590541312072816220,34240472021809630516833,2317670402009041363447322449506,302267467019816075650635364,27156778182317086840422,156867889997223168094252719378936829544,2476109802223759500195002422890,264782796933714012697237102,308303831273901288814614127,34978161647371867461232,2416739461273719729718365951601,2416730997464582686614689027704,3842681951956134581177951196793,34535493832798366832255,32616654085183168976512,91354468772952370909614726412030163184937676248705,2337514919485481402737951381122,26043881727984345999176293940336264,27599608148458812937866,3050424501049698372588841571981,26043881727981984815934859117729427,4549874753373461475668332866597104210155804311,1125473186273193690495435806302118689965776031868655259,380168002392596665094567311982422365111180523290695330,275661947511497510402856611,37045314008291889780389,295012731672674566862411431,1328615238961551985239942905657546675787432,3050356800613450062417428780720,12133042788574635500145474319551446308270249649,15173045020098098819350955460073141,2159214076980512723448901605048,35126023839124121130683,10304662541236600580203819610642109,2357267556533577324573147829950,295010370201167567220512448,28042438110221288937156,3060342529211758617482721498822,227305653569584767202825928,17363723544839014147705009826633417,14929656121781454110424799922886348,2003698232086028091747653624291021519001294,301058541308287839143499473,2099772402617957120832509253331,461828407020607583086941908,273244834714925284021343957,3050424501049698372593137063639,4050661917871631396599383660250,3050424501049698372587767830235,18243686561005654557808087485114705637470836448,1065681701128784267321395332142932783121537472054204135,388084079850297963568535272,261155133526676654541412074,20203587747834056051599560899499755,2515784337298990668047894386412,1383073708244919693518825412260563230988015,27599554059083795338993,3723877189608053051911195858675,696975391846130435672271264922239427548918,2227012519653604516969650643044061765900023,20284568800803837126079475362961146,33059303711606328694524,10527215014066920793875191635034399445855442689,229723357652873638582654729,400258473072396,1802636566058884298466207143694,44214974365898902536844484252674918008472383723280,74445287386268799915788224592718534417,2387032521352242679496432883475,2297896000754165316753297774356,3050406367162404153156858976022,1355848464654430051047195619345174988789528,3050387024349290319090063021849,3050387024349290319090063152923,262368634679266714182948636,19554233678300153756698561294374687,2416724952687964710671736805152,238184952586128548187150128,25962742176372263129407868882032436,272040631477986096472168248,212694653870081251430629978591428777787,37488107906035924113214,29856974740725743968868964479964992,14273783732318708385147032071335276151709800258,2466258269556552562587142395716,20203389670174215473067801991386952,20852822964247396924877779189241675,165508034338014074766343396832508057423,2387033729982914386746694342484,1350392646073704789396568972646618939692889,3723878398533872664338930374494,213351479115658648808232851994165286752,34978125583382422361953,3169263123504034417097611057000,226094366260204621716723563,3644650234838800546445638768493,36601078573765005842287,2268149173217337386396398688113,11151407181958336186800365719537129890543671154,3723878398533818590357076350836,1633553424954927371564205739463043518437241,15416473566350498960768513977292668,27585225980556892053241351174395773,3050430544645670673623737472895,32616690140372225660801,3050406367162404153155515979650,61149356139072222536005628373580420995,51652612997558112589700,2545486433547042891815905335174,1802636564730628653166572017543,372357417537512892522469256,291385954105702490733385611,272040041236183747312162700,454574999820965605759784845,2337507670653596717376547755918,156867484299486894317168105230293473167,3050430545678742395942117087120,2812711000024906160495431030673,3783298311641415384663353431954,165508034338067274143558590414060197779,2812711000024906160493820417940,10304553583165017636569135665092501,33831970449157917228006705197619094,5274040587752291319977939710023575,84415876746671973370733302711711668120,70456386216586847059251190246918002585,61151628056164430698994070552520234908,85080409288071160260177547784528467869,128617809089700860333219428829049656055407378110370,1248182324174529051580930222212465619796093981994129315,1017785366616355736772187849979763398216596598760806310,305892915610443749014706087,92813695440231170980722533608177360453465528866746,168826722732649296865165179833790928834,1034582693024457573763703387340274967189446,3179183572322485750752964515783,691534197289090749127813928426111381805001,168162595690992153077147721030442883029,2466238922018766147526603741145,3179141251653378721863961188314,493702996285320947246840050475677985361913605006399032961075124208,40642227888119211807465092262225024534404909424744167855148087169782192122,7061745378840254459,2476109802076023411418449385468,2476109802076023411418445223933,814236919220708793965916805125134640657070689655855103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 602562291619140151679354991033510518059082889984944035166366284650275870179353657257439893738027764399637144458570631070274982043554577522079893171990817167456004318647852315364999141676256203004195066562742463928375913351408546652981408730458143512925125618579878813772655962429492509583576175485906474010734013451105532277251334571495948497428845040536206051899858690810093790135505135181158056765239710096599489891876785843404861493012592656407406165201547142187553759581006590404711096230598083204346375662425740436288005521809461769796296389703011842031022248157524794785891689109790584326920867328644900389308648988860784177212604281802325413676748007070758210914084063785547653661717211983629582311159317911783267999958085227434627372319133992871970445065484068375474795902669801209177979347914504593013455031766113321802870733685429083676072754613379979585377435753846883554418934142148784294083198023717789986919216152127561084986821469510881518759511090063969766463905616094133300530765325098284528950828699740146604371415746753140718212888221962053160026723052439114871254990618845929139814046357810835163953180496776759701095538204641389483542490894050161995789616062736322184255380545843315161357786089030786226821712545118015038318753383500219554943737493470281404817777377210038900466055559084218659284851323608202005311349488118038082518905767432927287129100862475506021837725410512951674802271277614345432988082902923470642050727649946416208037080187350597100582440934935640242477994641486543070730847071039281617751559674171652218190119770004231831328523771717672733592038631279344103759941243029587569798471087844313531785033807686033569947996013423458541449404687295534464667179824357235130124374387847314238180836320966086970437064710482293280702680564966671086724598798555862517784020235925965240142104118788856468233260395677880227760268982168613443604327104570708195329612920376693665984488216277900612914457572334640372087067855910246255352942062735941191280409968662071054710549509723483974729070390758884158649970611059458552060042036933154963208098367216732728467118481596951152785227884774851648981265576409993770221353834346135105546121360462154038124554622383924949145929938168782548083460012844649344088877331904515270796168646847652229434108395157086481862621174367940099101995509591546755789928396835509049867300463440522082236527606229982379454025633941925841679997565497444785955453647463762883143486077674723033497363116618960397051511277038518718081945389310002705604652263201077061233302137161660700514373459287030144518869120292394166780903610539017551754297744717689630480832765122913598616254645121104179646765504817358969614418177058317059681739993204298126455180562261973182825594896914445687315076254774010882994601237064949101196515557307468369930047220193350682625869284667556101817550835339002609868739565001778859639369812367483116156312443963327066684932150041507155349991096871181341515675649426335176273410601851881464222091795926864344980824131625967069804294959838932434014618669547695932956414016927433376130008311397126686195486622797241470100449706581136831379712046717125080868894850124977989745839969719460381892695536698273523971120746238563509544510394832007048621173928203391397883041921303745173473508500251981813068266105476424517160609531255010584597609838254050091228378127250258404351649768361421507103988964123596431501344354776490677981422191557754896737819094796634008765151966833534887120995758882882390964210616002903039350550462222078124673164254455023048580588449044170965511955304416813524391143995008592478130040536025470016444758235463277186337446675592820842321610707557902854325542087059097203082010010967472371432459713035479467689687979804910716231943065021280965070050650)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [143239292455853678540129603502225854088821034063873,211586961295173613380835477,6866412216730419910959883594036433905282833476157209450746,276871612173775768615229721,2297839181240535281210862246224,422945496140238414198815158201373539085082398755263671539971561915,152215024054979786428379208037089089982,305886274782577213576649154,85077488393296385530404268844738582980,51629088884306447045753794849043259708692129730712521185073605,2139417916241367092773257386439,168162108823963475453314749078850378189,1279587991455373225444347238483499844803027,1904777180030359485734414847738835923571284996575838380560016080320658012857997823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1737270698975688004912912345359421853768435264349824290507054001087497832098702996010802116009508546625356704509786914226856343915240030968861996263624377999417590274261179603220897119410439746864393337436088103387717478753724243335828523778393891397529809499147552512471234424707035063830016721823238836357151816454756320774808762105189846786701089928435903284752858873906478118689285358032162831353963554103446474351030253708850063581160070123819068721189086981954756853971828817647329299329888414980339388294719117651915824298210445980592513219696906346496436355778768818652657147879178938954869186865870136543685746977108082154111559356448303490873384573570474138333834378441009593415052370767338792396425607759323107399059861358582852736875245080366711201537321027479028398267292987223291037844181522212832253906606578448071601365870316657246787891032296369309673779458344717935911681134828014673750664382859367832663856692972634993085286208537189754720717517265304478217482992535615518766095625854181801475563566512640300101856104127955676273055654389674590669046212441634651271048922083236950586346547434785908078618270144106352916611835776335656185611530534092610892775212638771450072307168393020727571825489041500739420718137767784657229217717251076298986938584723477747805230110306611998686037546544572382057910742974722206943427297048738491298280466673438266620039036074436757908589369462618311445738038443215538582121052356905645703594452995981866627269096857855243388794768766039560821028755211402750021206832187599350859227031323879586939610924084830185396953345690242371271243025824724370734623382905268270648350033626111960884839357697705526992851055611566227118156608606477368746790036323544510288941530454129357369519350373724813195050202426346368887354354804782242639325142660629546311145902513794321670700533053223817732588388220675952729338852774603846356544093242559690056502555375670313420041047062743855269322218228640396705852239300347876720576712732806730064444438380075667207665381913457478600984090633393229331019647509870931781184089303879636221219793258402216729787522720459310961314209620002712542521536166358640474536278698262864254925146667800503525723985987476950573561923094071793952050717184840645936375735111252966998595912186029819420230135955646117088574871848636915237266630608101891396419032650507788027026998255839783898645441941298657359526376832065262813814509535994008999767147912549543595144619749813266259838123011452548503924590991097588761944223680756019637536529872574317061907816125467514011834684142647960891356270161197404896884043608878327306709530081561311442044039960866598517367689625672460448558792699390725950064146524554909867042166780090375354954929722138035260286884630752076610919279424351115903970816372759120156060817296982732)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2387032521352242677289356565035,6302379002505105212183684746398307139591258149266693987093,305886274782577214113618710,691534862065506381993547226121776928299801,149552916853302789721866118152651021134,19797890041790804217986280237177683,290169648056909019190172501,35420883443539787684698,14929656121781454110374215408589664,3783299521305050719057461844834,14767307704805603044536548794768228,93911472070385992940322011579552834301023569517415,165508034357877941549583518699970304872,25962752096817538851017276697385833,2505877187107259009061049015148,290169058301530614695238510,35421784130494945860464,168827534217347835416743207786672626545,3179184777706134175465432161138,51629113491036606144332516032129698997264015406928563144661879,290175846847588086878772088,290175847388020042164214650,10526975424040180452005828768663254702357158781,5709682301697571530745411503067556399972752255,696982702843971547809843369277776825293698,225993748172820101457336099659630549892,4209150892753042062380757425029,305885831898583260891945862,68698918424275261569133435305645429601380664548232,94229994377,305893801648711407458753420,9817646992406181923368472708717455,1377623208685944369152769933975103693593494,1377607923699807780424725137978157438802841,20690533961144451288005237861161882,85080409377227021309897257387905948576,3723878398533872686337485446051,9991888207700448399218985484857600946503326629,8631829093841191302476689260191927645102911893593710271402,3050387024349236269293706845100,310731276337077914300849069,3783299521305122741461758974897,15701080468230212646199895975885553685433949106,9220037974896929349874073808714305998452962096979770481587,2486078609993132530298377608116,270822702007711306288634805,1377619889185985844709109889268036293827511,20528116209848500429803671279573946,166171431005100277556888149540350041019,1377619889186025468461773578353866463452093,210374345297958748374375358,20528175646692177311374811869158335,305893063778948459345583040,990970050079479301606182272353051282119617,3892303515982011415768521120706,3852689434724879246971749145539,3971531678496275753362065071044,4011145759753407922158837046213,4040856328371111521696307944390,3922014084599715015305992018887,4050759841010540090955609021384,3931917597239143584565293095881,544800681519025995141676265387309149722155463737547723,18243686604871395363286530539244170796186409932,990972708859989429932058085208844562209741,33183824674380810056619835095456718,18243686604871395769335699423293316441055632336,10225355039473370375061999225942712136232381220286539897809,66503721834294107546643739537695419005296600882131,1053657188334801727607673143989276171365651561163463636,990972709833663945243910389796644459846613,51629088899272224079642088102646837227284206743101072609287126,168165272978969400483782692774018194394,20528215261982803525615111791057883,56377825827973983312860,1802649865275917742887087381470,1377619889185985844709109889261436808141792,1285031179692375124935211072210750327495651,2337458097758224101335254604773,92450862609896919042326955842114733340582920002538,26043881727983313431868128942267375,4314002890293524441309688743909239621414193683593858802529265085488118,618774197827264746684663739289481335601634951908733421930986806271]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1223855686641034794964577367621831659141234525508015336971647153039889023961255077682175631268967706146159241452260480525180302381827839671128356186816022805496938530494694088383289777828688333710226353984205455749290155728042216252645505260840572367576907131394421643834475292703637092873901398902000711850193180502632946493063296213513947346643922295294142535657049908979720859380213458128702877834608148142567192043112115596070287088291165545735008763727376030724285366012762866054501793202570099641533425937723386512598810390867097146460599935151789999820594197734211372652687932518638047063327720992129985298866365571398109507042570254171354690592349698061919048294873364122828807317439143620729782268812057411934078190036228064235435066485388239738831840352517524047087968531867658409492762546690869134310439149862995855460421138474125385421386188396668908261290862752507929496420212092943290376743972699732511399548263625207654608368702512055870792612314581745711055988951733072279291570129973467099820775657825936727672926667700897794369956831161657270046454419603173155197467900386732470509741116401305467195199939840559251213403270168708070949369727942885954664812750438263224439887238183605744884585876155797130114959415066277720399477345091280351541392587458503236635796074295514353482792049953594593371637783121371922389874789380551104587760814350429845329491560748420390734654692661514988254793907056861289427219357607637549209473882951959445218373777840921679449950509151929550052879787343496879197679176692206699866137424779491906879602969914146617932411577632280098694481707247279309551260422152569518046716057384233976302687757454409593540927162218054698770241839965046265922226667524596391477554424193318581847387735456792183108026185872382406365784904499659567498569423616559204355331796860418744269067932121072709793119481954190999954208862375093086134753605802563712765393137904569797179016777703103942846703738208165545152355612532260423434472062164481460041035769247897118666651571459360695420710452741193157154638710431076565275949858203996567058267781067262302291386000456903537493680789929466641929944730175268645027112050644898877505332944977247178409239305675880468483745354369678204145690910689543721010392401561476773419163936736860402639287398489147901880616643970509884233815615936720624563919250285692542976447523384731915741924707972473020686455569391141281611031033970604623539455551708684598518286163769049466557195978720782083168167268363828006815315083983032752438076573017586067974927173443767194939569145699419043904484906948937128529541979497842781833820751920312696981067939704095822049047412969438078840161153132796328043418520945008444859764338815119985613945270978894965196646440100092399329727635562165202362693685804427425270741005441185925907356299228365622113309585082977317610908122100962347928815226107291044533436657610495980156105782958870574721057641055637359712755803883692235276474943020250385739213326352611207287450004031271442343331107586747857972041328962349075710254543508008457412909407474061759913094787297082904552322244464035593256397081672654495825588926558098835004669504676325617627277276943453333918041147537759800958)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6204272365570257350452452504772239479006783290946390531089,2337458099824367543779434044466,31364946234620238827547303559929470665483911974585169035336713387763473556,11151646763342011322808565564263062327235648669,64482852036075087089817425916139774431399509096230525010648281,66503365060493855969214410439950363812606723169498,422945898585959112397810612339055389269808102699162334458912087260,1377623212418313820453000513810633757826272,8118130106725354925127406955185882530178079969,422945496434477560237407537884322037509007689047863955223005273332,25962752096824622490822376517246200,28383391806224695987649913066188703614102924397296825543725455259741363675,66503989492235156340775987545400695381287722163676,86236982700963735543912806904997504099401747602912,28383391799633839501023990172453815344073448451902872459171014237819411944,2052732125894009196495240824240354154683883,7871441898569571663513580794668763466310486766266488135166,92450728674729381846384321256063813057006615862783]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 937362533279652975852462545720920425519123597016662496825079810436142101983691137261578145367233322614632598494618659746305598096333590077519608873071596887650445378515150796012118340566197543650453337774468348730201116533498245810726979935811233393495635778016511994203728515399700971598896540568526701548737440192988049370838807821148741395614166056544801315301033322730757757111602918809641268273862754831694950627289862956367976976895463810462977694930773662390826316062864526673899313015748871916337215925705833012266666558378391078448277158676898047282881352731270680213453261620224408097460709182392702122265577731104983366395813551799062201538814197344006401894533381558317769012864142909459133184633113528794978539039063828510948474558637102897607427979620678853510828546740655031409953871083002409232558130762083813958038462865812456273558480017316020150931986157755847665026485985203843500419994315816861403588947504863360322823561120671479282335817399108586783987796199347435864529673569284865745487518286602640046459271331715044742976934464579528402653874511010659821923818992780878075165069413872387410652693880976568609544383202312562869943229486104127178664561432467691851758946510209617324377526340097899245239790062880315448493215470565950359255954561070667634243088579803211288421497082748595403176103642969669332942656814757808872119716381735991450609286894282938515843420139022940742227770055573656991779871652202199694747566360454666995457098667140358317697740579282787238395036236533094419237359681197963594330135921773163616504778009896802322895043123511939152921171210006222552549631188617275197325677311685330463735732975668294328054102021713843553522448375920064576932879453297504713049487938192880827395385542464645395347608434342782023626785740925316344352628244474660678106247317337007263591117289707131544485940724808736288062989955486786532089926303460000015714234462138508867786348305797130921227000316702327914516843987727651510421184572846692010104600928485572826328384488025742171124530514693922308476594262649031711562045262028658971031973086195662402493469922431769903105413859578201539211828249459705105604022293050312210166257328530987121756937685106051663998050541861874600969809699531577933570440599045380606963152149352561591924394690153478756523184572132576437222338717110961560858679839728626170077050881781006736104892861149273437090469398823248252583843053688806134726146136812544190753531793194735154348093127815562029041283029232912700941321674691469910416195094909350578547156389527070454081397057555690757336258856461707676387044664203091193125064053777009910428064451106363491778243423053264730616014604653677746130070875326241252449202909393559279585821450485201330302012780065594474335035281882302738957032999782650047892274304371632162494952194535570651674160037152649228192796636584909721216946738885999188590204479583235323954238128903319152754780)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [33059159596418252840549,220045751854805405780188775,696973396706349789276969820066295390445169,643803781651498107510304055175,117291216078104662915382775863175424173197870374800,4040782583748739252703300100057,960869372116263080556467894140958518139693864266702817,213351479115639299944514897552012353511,84415876746691316183847136778507493354,950852806093569372071737761773,6302379018582069248632577669385710673497411530931166945263,29856974723800339790458168908750832,271177277784204729332733247104440246257,220046931581717402550444018,8118026652245585528981794562685254196801970163,31436620943808122167285,1852178346737113741768355684342,696978714185953157066639443543866603249662,299840462894860618373439487]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3098835857500281370565767401949010184042164092183775749634609622303014853694064667588738118128794982297906185688833054359212575108292642759041724456279577364080341608296584932111371367410541163236110778863445291683621270421595316787201892120250329629909815465482182368980843542400325113184549830702261795510077567715223171752229772876604008270967933937425551633292356730086867502460020769325949215437324638101136827721787346948704840492621423486761348478399937525689640943907433590305177094422296247841288867593191490880655127568908355587166991400337210159540384685575698197678824134737948687951554454641507215920710468998705575011415340108970422115020890060667059642265224072205681791211171692382149422670024209574721167352435547087028551864015867910664288677671146797470720492066183285071126712222109675927256006483641981341386155438847991612100591732042842583634015009779455060874312888548384557449041579216810517677846957300350800573200869870285705406725546272181230897687200507080486404659046474247514681080705292099899881930459566372513572393198316582770695669997262126149333604332891486265244384594371907200333224043816782443178757587537953131479207153398302437656364912912999626302809400250551469184906388741202390349473471557112621921276118160606275274178378322776820319030008929252398971866104043690537804576354500819155506229327999763733162641370285181660944808503689643069078173204839130233146481631428969597698646065472668344997872388017628121192605532101232000887716186131486599536026107287892140758424656212248872323438720338648458844162642543212652379104749972081657143869881681611123130478884909272849125567010746890834645180149448814321321338129351439992711910667631844702100062807178966611233277548273063692702361627123439190183474322817435534445719450908881142900766345493419147169503044430302166415498283840018297891718523671419258435575616192824086211149408695332697833197120079058356242633307466373761475871792995792239683873014649993668546439620900002478423990065223934748577738130602609823724815231246802837091042197990754663460845032185952445043266952574902301221781555709526979767840738225233116041273465813779531970061231104205186695129895668942106746494382283344934421413085663741915687946428693654343518494247642862913062483864067760377942062030869339480805744809769096288030212954881104129585194572373169483394867363863522150754977678918469527254636187703189200296884694220261367248005869527656526561295110717910901348504922775342662917425216616997110258920462557092498767425445438157325951156243577453268761787318864556540338218028530100688967540305635328758627707142640503904308865888478519643818304982145489994077400211146530161166072353088743494976462065435504391180840069075575954522706270256797843535508267784808473212543872882998088190275098086256057465782654466742223097973225880700773247946383054925634273639756905870112415568284964399089320)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20203617472902108736125902931042319,10304672454430092307594128318242838,30992789678531565876379096182628375,3783299521305122723869572931609,162183666145628870042725544627421126688,310729505017173730605604898,6302379007255431559318080053307153219946218128597689737251,6302379020408946295296206317140316714392765305501082624036,6302379016024441383303497562529262216243916246533284995109,6302379018216693839299851939834789465318340776017183809574,1257880076069948437562737532969,3169280050826692272139925954602,3169263123504034425896656478251,120973946877888219313083981819987009580,10304672454427731124352693495111726,26043881727983312981501561618964527,1125538956567629840862081729957992614000231797861064753,2466261898843615305824466575411,14168810935221840748597,3464769503175629573883941396666722096693515281469597975151573820416055,9168609895973645505203130618912827,10385792168765562006875540051238973,2466237717670549623838492696639,212695952657414641418607674908066127944,8386071213886088814344143957066125712631210063,29856974740725743986942751649833040,75530551090355645234157510977093386921307404960805834832617555,6302379002505105212194985781412130958376150843912153374903,3723878398533872721526152503482,14766604454508719723234773482741948,33797804220431612354754,1274160090313868611150802400347235722928324,1822459324789465032247671529670,165508033872532901596220378094083678419,232516745460840732386015666595975757850530346582938433667090397980352914039182,1633476332651908203577871701204105530614197,2416739461273719729719708131802,73925624042457532236765238523443039758653943634741977728459232,29856974723800339592255804840255969,3783299521305122776650426032614,72754700775,1225137494862345602009317261891118291231209,6302379002505105212185680941151492492217711012002713739755,692819290209941897975134136592161486965104928158612936750113432051,137389272077335854617954125024042401495030459146745,4044403422215187133854977267790614162919451925415377026089358794826236,19554233678300153738670968645362173,5910015254751754687251775147020904170065447373867958608383]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 79053344749918022449389625817232974649690898225405333481407956198396667736045043637517572385274370374913232276448311112819468284287018680982734353072245336937362080818982709227722525572211468764759544539667694581275183275607151118361368817942822167392605165498593691349896875001592853737660391773319586527789568389267355650725969060082240130917820430273397551502717263441867688806446312896859417750898059548388032091532934414503759648752379630394026231076022629817469174429092543384309156791969512707073970323653844465043197186452360020310780976410142051774688489320729957470003627671816419214985962070717457027431312977989546213643574025841037648268134429775142415553051172047380282347898759152763653215009931184453617665157427325644091456115704006550214393755570638417899859968427234190154335078010792378920992609642745673922357777424791293733083566622863489970586249705778918049633748198451719475808439131499634248134663018168835125113647689817432390670856076469463531897117765924782090998576953711623565663065170777158584561072471822677831695148467078547866179624506691965945057792441593280351034177842131416013340505476385138486080571599670552108367917451091967408099802658462472334066051677957200776271330817348740770550920725629732149194752192346806850909008552924877999531136070747868545112855521784403065888497722422808357656686372227365789307551501166051865365380210321644271439897764663148551596308752729192324184654083570522505717799962109160136220356199650661830769032215861026272203472213070080129702184532009192192747131235363552628302282827439040067379661705892618284665133962031700692029807806378533867990217640645396975540233049662041824021654308407002674140865875004315460883254221629143372251275931544330909161142003882383116185880079092985023439852813265738694121535366726685557305562940661687074835492035914936203337239747278327743907316780444308114270487362724987480261426332917114178686500136667490541628445623509923323397813105957127251110278887659807979215680160411607400520370744458216775164612603612944157825652629134358600907847242361937345302000537452511387541348885774779843834058562042942285494047870224804140436838797928349939790003434003533981352306088796793986009918855117771790472713416941155799822151766083639881394739990660902046814234812532503727059279728120793103903883362146063392809423640030405064584062031546826649338408452817859689468158919049482991415352600349175758087256409636097054745516571795830612084118376891815412601166411757986757999509099055258404427340300139521903328953528008744431377364072317771731742614174952586286139970754627041156788459915880110799722732879789050234701890816635093845987813670142320043272464893272045067698314667384175248000024849186289383698169297944850517849123664899136198841710929910512902205307115599568194949342099750618264732075349288181293042847184380999482090004699849765267046359537527818489645970228210487807882378810521659233948970550680446917961255273182047842028828698193245988171557156246446420601075462952761937180609663843135208241321901970835061394869475150)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3783299521304528244314002268721,422945495355570764990706036325139318928232445520461899638334464815,301058836564314606005330736,51629088788521821898225098277052504002584002400476684933309233,29856974723799454148540266781778740,7871441898934947078282849026930468157096268791046247490362,28558900509164714061609924083753792,1350399957476619642262832973909523528852329,2971186667128732985183248458603,31584104822205691110254,631607277945756658586032111525663819473776,84415795537810231953065727845861958513,25962752096817538851017276697518962,4463010185294759203198783602458618398326740282127847465866,4327494385573817925458254736554050097818278220435954319651698140685275,159159039585780579667798112847854804393136642752875330469949869879800609755277407822980095]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 575670542349770904753309867180777154801367036393318679451695115925173938849691161498042558798515078758398195659394337480864751209498766279622731099779577927452645573897055028720045677669273552245835655455223698294731791827101145465162091929374997000616373218134953973356655079764593934296176329555275462184140764425893204782665620854763734975729973107016706956031475141060690769635725820157500666008351747618589948421171800293003746907229707912679678129282730455099878107788887110537384495739555598187915791034054878413302938003254800070256772202098383336864794187147927494260970382052331169334554136906572527813518201008304748265750394939223835496554007610944841516124305674475417716940209665031297567214840560753876154809004507076489803734204729084687879430995959157030502171755338028344104547446156856835946012746940234282868070145812048165463688304992323912066851648744616413174354792743959652240930811706584677179281534038162973425404258669710383050630150911079263174441796453132342707103538599626476136932869624261811622605770912233858489288715651447792461706609718604993394748043233419377919697530147014009471029763852021057761031609851108659139267570890491875049079240085463438577114507743926926273518402196267647711667787170416554861351711035028370267390039529162312822817212427581751078387426179088210267645332276791855825158349090241214263554743555696436927159212277928407032534213245451429466168086425012197289073499212579919494253680284155616518844327441623406524111700083450466860143631654346344180397474522599002578607331301300468655997639164999462146107257667749678404089684651344320008156266633983896392026347050703842159951843915710630046715322958962782353838368153999821074447706722125864164479407137381102374388543906038124956834468954462998482388692304173463889117241009726089782412362001251736374775809055606857214406987650606388504146534766038821618982482822954313322742041705099435634975827450331703995689652195507248091624875199623732367393045576443171999436716533146289616256408310810962571321455092539894268875602607727181665915595066478877572637455730784445609302990447752659700788914004820990161572505166136543620820677102271945985875586455815451346896877996229339392028900147454125592515248903482248027400305655279265352951575501944477794502853821076073541232738113346661801109930616183060012722045271865563756338845567908242371825865542837855292880122461477776040251932896070535607255669912152184254968499887733323998409530187032428948712245447704384222997170516507676322549531104765682886769300949319896947929447631699293102833392205824575656999866159261206784709657993240900371627865998167333714656106946110238092937072446033527693873339255431014111736042346455749520518425188466754428638209529911795812683403061308316474129809657733644455997088090789137618517064501813622079940740430977772)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6302379016024441383303496182424180356259519431040987735049,51629088788521821898279545449846108267606499697322007890666510,6302379002505105212185680941151492491774971120043965719567,220050622912362271108113425,305886127208633388045313043,226095989880202763410220052,220049442140518403764790295,124962604648817907663333873457634354200,475134706540772877901374494,489641816376148427997848609,494477519654606944696673314,1802636564730628477221088011309,120968835175922738574861149528799847482,14766604454508719723234773482742843,473925781585963740888245309,478761484936488648791761983,14766644073426270429672445659194432,120968348249481409663679603884127855683,16771837421769348395795847921613321658751034441,117293624564035938356561177470644715352647137371211,120968023790391191577770456614251013198,13382069657230765027853973417681252508894635087,4314014412239457937911712673928199939931034336182163017925283401344149,1257883702847407281449993217175,3050356800613450082207563687070,14318069404789543365324659080500817084430460063,6302379002505105212185680942023010742502929980525596550309,33059411797997385589926,270826244899466171747706024,270826244899602522196092073,3783299521305050683868794791082,24339891873029890508270741239014572,6302379002505105212185680942023010742502929980525596550322,77100497796108037216498384104569218227,301057655846588686485726393,120968754046264977022418402837207852222,671442598231348258419994463319137199500163874997517969662712128705,41525759112199461401493356916096558303892780679432925407495139082921485513,14318069391495640289815795562383205054618051799,18600585601120942587113599606697196462533649634,33945864616760112260325,960869372428538847550264377993671135090943033590326526,1143451848977090127184075558049867242037152568412153088,23041778044314926414897535674623235,3464769497952982847332625264710616960798029878077784166285972226352392,29856974723799011426673701659518218,18599812464296283678885339409465727445889885456,301056475002731207444866325,165507466272091267261161478448526075163,2773112635984218767575747274013,15701080448951376362727779281095156729358755105,301056475002663029939316002,17526121473371511968435389931463972,19148892559436278196878197231658279,305894982708748275343435048,3050424504739119251528302044458,301058541308287835116971307,122303742939724106243432799316817093932,1802652284160952953657926296877,6302379002505105212183683529453724875271620794737318864174,310731276336950367192032560,310731276336950367192032562,29856974740725743968921741038101818,148888302379985734306245737743995872571,3723878399419406489255348446524,287144239879220356423263423633149568324,6302379022966574160625285044208604424789972271733490492835,3931917597239485917518923113893,6302385011106655452576011967089705991143012358323476276647,526613087431742075665113980753431722283976487470366120782001513900,3090549690797676899865492163775600658084271079397476665290449016039006085414036991]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12468561364635707361368027443090919779864319658482303652049234834820775703332974456846356161310453577835151655246921628206013207558846720769544314041118215317724208672032927373356943445370034440762101576248272692969748856501508459755226555436915405704483124543505193029497666361932381864387867845204990786352499169414707305054283952927634781336944959732211466219272084330235845577910281356492503988951958552766135025529625651233167434721972996791544386999824014296486896517196823866620401008120525377866353014854088643379385415783164559926697732311638754342338136278966218667180621096201539353735919009011108546506201477693707889962646903979421252893811930514766474628295491140873150496415673248072873343736043135354879584140755762191840527579643308850007554727556698092004217959305186264003185304080197099528428766902207758191161227120064220413395342176631135977838911093763791281191644552878116676778927001378290132550745336472787102510766140250847801615946370048850831195311519663974083014242996365305417862733737993801998388727745920737475644537884106121772296944856578985291225599350167621570839518298647794264124884754480025784993404560952563331866440245143513671335210782503234288234081828024094617826189045759663733743326071724151328222031304136045966451213779732769857155674165897801566270386692462734643199115019976119035429243665192367362131778853235277854170035166107253675411126691617573760792489172124016229361042421677798798500214270742362670473691917371207114726472090191369773447998944427492667988239205197054380587813456887406914045495790113783422817174789238884294562129140608427064892195486946060283634336177790563137617363753350196521522926028343148879223740387592983931633038882366861362394469641452110480954055156551170460156554394327681006653097943341748382143551552989608799902296633730818990717121583798822804126413434434859752504967419612382521017888109235884936299903977842810506654191732638502559330310511634911353512417641031326646777675724826460742121967067279496064914020703330415377744206950941786554544237819094867128016118890116728123930994499513061052073234710849060025055611460274290206084089772463289459925206989103470833827650036984221676860605448939350620048232747787257410938558437316477824199226247642270880276492090047455771481063653247342468922386426166227940811439681911755885098923673289378586882223378202753888646064105820244269218019027442765396352102391790859140298096974192619935714629059477839647690480960840351957389115444709023921296836309889850756718868654233855515629482030397639285905646759053451263496999922989271069017933847558610527043288992188241561455927342421506306967936318032904212464879643334219056582754998276599596458022882027676852432652146529321266428880677408608177617055478896331787521517763526580314193792089571254785269378346658630011976978816585746415495783048757918409888295351089002650259787316669916073489113599117860628475807446584486983079648749105107035453079816369323434006724599814596676677428998300680430949010343868990977438070976859473927947885464063317088629495326876811234751508689793175945346004047282376411052190976382526410778844767832222212851642693431962028664023602576439886010827627345977560845453414559189027640157568854946723255626539396535163879764551291263453323982217598423770531919113414643389)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769333376826974384841953740709433998005598604200158945,769333374329236476096640590367601307459299957002905407,769333375801140105709545076198790957463773974925059948,6302379016024441410527416712107593111433560518658058266593,310731276336950370950129634,232516745029473357787035207072675686411756821531746895805368054955335520004095]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 466083272521160550259848883779952473623139528540414294724930139726112353344840764710883311309478969094599634161524691378723640769802682779129729728307525621581137855402152068201007930354698453951013363089726652280960910036013268426162289778965470929201634698213825149820554839755244784429117997015477576849529267604946865909182829710705401046221130309207190772014656116492240501575569138157160589273965752202992310524115758318546012768184507506040006347615378204913008713115258647748221707345618667895766105323121664272064894221352168415009270168878918370879794009842169088554669773464410723728435286986053864550191448380837144123634195863640885115827690766411431016109679978808228266738871293258774216700402155625511790269946627865433663123008264533312090389629441992634439767481909216876445699545394290089788208973193277914676065364392292268303721877108368078135098417712810504686421050629740152036822787363658460171198786169909857106460281239841787987407242427019992833601553993803747362908948261132973078409798340587014183468582609792227472112753364774744099690977464471096587658130349443278106767675024970390675791935867747607777770550745064697605126377294794854457581078568696870888342958940640655268727601641801885467336544858420188702213835633585722246378499645731647578731730063371997494435721903946385356705555241202368901929617493772147770612800197819614314943272972165433638715560245283221031700388258703564303924391132924114411239579884462975361201053201213289843879797770113266860654337367500729973174763092558591699318511410403424257337081846220992251463636236109058627478502923381046425644785280733872501525422931746112312815433263503293910025535766910875619795497280858340789244908510438239966688280550248441606050913536770287849401918260807053551367280374632616196129354563192205459132491504633841621306750459594025127478089753221994536615919220460851990666821473815941574835443210010092943235718348642798388305281619078663943383869863639137671517249076709033525178691426165879382863139647484970833414499248701619541019031459145125414623662839741686041436163400333600682627626799402998081944082055315848716962117623327432726702130712705083911789794034414924887561133538024461134608172698615096638035399060898235036138354161202351034134477253810149161795108498136824925090980909543322847350124663704760185915061308358736722010952598530124546803858532726540700780083747329619554542078493097973139694215249147442323711276034723036499116427244438334149441277685040198717736492160933328165488807731965969456637782896018350523843421814867089635064753924572675499790442719518382126476152468836621640511626734458037417365295502577284008324144470249932102865132482235538633352364027257761562302641348533235458693355658455228843427176966960535955658912624152237)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93912765421049374523515697066357581476964252690456]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 25 s12 10240 (Replay.Compact.unpack 25 10240 2860013670307804967091583190061052562104394352638644681033930148518381344143438220328399450839143619745685160481415015045581589270102920)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 246058189629296915281373107356644158248659480005217346847949791586840232329216 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10264
  rw [show get s13 10264 = 246058189629296915281373107356644158248659480005217346847949791586840232329216 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have bit11 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (246058189629296915281373107356644158248659480005217346847949791586840232329216 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=54 ∨ i=58 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=253 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (246058189629296915281373107356644158248659480005217346847949791586840232329216 : Nat) < 2^k := lt_of_lt_of_le (show (246058189629296915281373107356644158248659480005217346847949791586840232329216 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (246058189629296915281373107356644158248659480005217346847949791586840232329216 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=54 ∨ i.val=58 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=253 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
