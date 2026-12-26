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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (leaf 20341569134595))) (.fork (.fork (leaf 11545744547843) (leaf 20342374440963)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 40133852274697) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379454313395251101828)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 88520417992845) (leaf 88520417992841)))))) (.fork (.fork (.fork (.fork (leaf 114910844559497) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 98416291111043) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 117108257235091))) (.fork (.fork (leaf 117108257235077) (leaf 6641530511650192507012)) (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230220957885309060) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 118208171532435))))) (.fork (.fork (.fork (leaf 7896026202252887867526) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 48930482233367))) (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307280507017) (leaf 119307817394313)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (.fork (leaf 1269787) (leaf 50029859676187)) (.fork (leaf 50029725442067) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562)))))) (.fork (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 51131384569883)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165847))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882882575)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282391) (.fork (leaf 122608365609119) (leaf 105014032031895)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681))))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817)))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671490523280) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 91820295217283) (leaf 94019318472835)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 98417767637123) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (.fork (leaf 55528894275619) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483))) (.fork (.fork (leaf 125905424130211) (leaf 125905692565667)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (.fork (leaf 127004935774371) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127005338427555) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707295297670) (leaf 97318121824421))) (.fork (.fork (leaf 128104447402149) (leaf 128104984289445)) (.fork (leaf 101716168319113) (.fork (leaf 128104447385737) (leaf 6789194545579406164104)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 58827026571307) (leaf 96218878664867))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (.fork (leaf 59926403964965) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 97318390292621) (leaf 130304007577771))) (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 130304007577741)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))) (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 97318524510375) (leaf 105015240155307)) (.fork (leaf 131403519221931) (.fork (leaf 131403519221927) (leaf 105015105904807)))))) (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 62125695688721))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 62126769446929) (leaf 91882494582086001678942224)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030800529))))) (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225475784739))) (.fork (.fork (leaf 63225475784723) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 133603213598883) (leaf 133603213598867)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524279136281)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405433594024)) (.fork (leaf 9150449853405433594008) (.fork (leaf 105016045559979) (leaf 105016045559963))))) (.fork (.fork (.fork (leaf 103916399648923) (leaf 103916399583387)) (.fork (leaf 105015911276715) (leaf 105015911211163))) (.fork (.fork (leaf 102816351084699) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)))))) (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 139100906021037) (leaf 7084401006900703232156)) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 9371810785588751548590) (leaf 9371810785588483047582))))) (.fork (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 35738221944865))) (.fork (.fork (leaf 70922862567473) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 8412670172896167502018))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912811079) (leaf 4899528711)) (.fork (leaf 6912860231) (.fork (leaf 6912925767) (leaf 5839052807)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527)))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 40136939708425)))))) (.fork (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 57729259986953)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750395977) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 62127843385361)) (.fork (leaf 62128917192721) (.fork (leaf 123709085556881) (leaf 132505178579089)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))) (.fork (.fork (leaf 1728595) (leaf 133605092925651)) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))))) (.fork (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 1744981) (leaf 48933972254741))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 122610110881991))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 53332287348761)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 9150593986187843240136)) (.fork (leaf 8265118743802991411352) (.fork (leaf 1794139) (leaf 52233044189259))))) (.fork (.fork (.fork (leaf 67626341195851) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 53332555767885) (leaf 53332555767837))) (.fork (.fork (leaf 53332555702301) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (.fork (leaf 1826911) (leaf 69825498701915)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195679)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))))) (.fork (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 9371954918370892693662) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332555800657) (leaf 106390194929471084095537184)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212113))) (.fork (.fork (leaf 123710025179345) (leaf 141302345490641)) (.fork (leaf 141302345474257) (.fork (leaf 141302345474209) (leaf 141302345441489))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 63229100073059)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (.fork (leaf 8634112179769926238370) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 128108474179749)) (.fork (leaf 130307497435301) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (.fork (leaf 61029808136231) (leaf 128108608643271)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941))))) (.fork (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751456828358694338600) (leaf 132506789404901)))))) (.fork (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (leaf 9150666052579048063144))) (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (.fork (leaf 59930564976683) (leaf 61030076604459)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165))))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 139104396091627)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 8855504637150434525356) (.fork (leaf 1957999) (leaf 62129856929895))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203773485287)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 1974385)))) (.fork (.fork (.fork (leaf 70926084186161) (leaf 70926084153393)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419314385) (leaf 141303419117745)))))) (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 114)) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 64329148571733)))))) (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))) (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 9372063017957162926262)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 141303956300009) (leaf 141303956299993)) (.fork (leaf 141303956185305) (.fork (leaf 141303956185273) (leaf 141303956054201)))))) (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224719037) (leaf 141304224653533)) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 141304358887615) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841393)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525313))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 141304359002361))))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358969585) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 9482770504547611443392)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))))) (.fork (.fork (.fork (.fork (leaf 3178761) (leaf 3227913)) (.fork (leaf 3326217) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (.fork (leaf 3211543) (leaf 3277079))))) (.fork (.fork (.fork (leaf 3326231) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3490073))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3490077)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3195173) (leaf 3211559)) (.fork (leaf 3309863) (.fork (leaf 3326247) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3326257) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869)))))) (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3506487))) (.fork (.fork (leaf 3522871) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))))) (.fork (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3277149) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3440993) (leaf 3490145)))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3457381) (leaf 3178857))) (.fork (.fork (leaf 3228009) (leaf 3342697)) (.fork (leaf 3457387) (.fork (leaf 3285391) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 1138823)))))) (.fork (.fork (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063))))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12482723847))) (.fork (.fork (leaf 12483354682) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14227767303)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 647179) (leaf 1695755))))) (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16107044875)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 102264245534736)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 139647641436176)))))) (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (.fork (leaf 102265185058846) (leaf 10603847710)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 102265856147496) (leaf 11274936360)) (.fork (leaf 13892911144) (leaf 116559507521576))) (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 139649252048936)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 139649520484396) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (.fork (leaf 136351925076026) (leaf 139650460008506))))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 139653278580836)) (.fork (leaf 136355548954736) (.fork (leaf 139654083887216) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 30] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 3] (by decide)),⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩,⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)),⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 24, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 24, 20] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [38, 50] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 37] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 63] (by decide)),⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [53, 63, 23] (by decide)),(m.upC 55 0 [51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩,⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [63, 57, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 23 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 4 (by decide))⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩,⟨⟨(m.bitC 51 2 (by decide)),(m.bitC 51 5 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 28 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,9395605509,36243148806,37316890631,39464374280,43759341577,39464439818,43759407115,39464570892,43759538189,43759800334,81366276542480,46182978195473,81369497767954,151742536912915,310099059052564,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,59379802542112,332092513292321,340888606314530,393665164447779,464033908625444,340889143185445,464034445496358,464035519238183,85771840229416,94567933251625,94568470122538,367281180872747,376077273894956,376077810765869,393669996810286,393671070552111,499224186818608,27651248177,19596021810,27651444787,27651706932,23354118197,27649085494,55572729912,57720213561,62015180858,53959954491,57720410172,62015377469,62015639614,57718050879,62013018176,178140481753154,195732667797571,230917039886404,160547220000837,195734815412294,230919187501127,178140479787080,230921334984777,195732665831498,230917037920331,459649822396492,477242008440909,442056560644175,512428528144464,398961164933269543421546578,55572861011,58794086484,63089053781,55033827414,63089119319,63089512536,63086891097,34536232497912903700571,178141555495004,169343313154141,459650896138334,486040249208927,459650894303328,486039175204961,521223547293794,450852653797475,486039173369956,521223545458789,21745864807,25503961193,29798928491,21206896749,56109797487,59867893873,64162861171,55570829429,208931102888054,195736424386679,208930563919992,490440443531385,543217001664634,477245765030011,472846644777084,543216462696573,208932176760958,270505364787327,208931637792896,490441517404289,486042933760130,486042931925123,490440978436228,481642737930373,552013629591686,34536448719079703908487,244119770468488,230925091967113,244119231500426,512434434576523,525629111111820,512434432610445,525628574109838,543222907768975,525628572143760,543220758188177,239722258862226,244120305373331,525630184984724,521231599505557,525629647851670,525629646016663,552017925083288,31947657369,33021399194,31410196635,31408623772,33021464733,31947067550,31946543263,31945494688,33020809377,33019236514,26576785571,22281818276,66311590053,67385331878,65774129319,65773605032,65772556457,67385397418,66311000235,66310475948,66309427373,67384742062,67384217775,67383169200,60941766833,60940718258,56645750963,302267762492004626020765876,266113224183989,266113223659702,266113222611127,257312835670200,257312834621625,257308539654330,556419732115643,547622564827324,547622564303037,556418657849534,556418657325247,538822176313536,279308438048961,266113761120450,266113760596163,266113759547588,279307900653765,279307900129478,279307899080903,261711418069192,261707123101897,560817778692298,547623101763787,547623101239500,560817241297101,560817240772814,279309511921871,279308974526672,279308974002385,560818852565202,556420268658899,556420268134612,556420267086037,560818315170006,560818314645719,560818313597144,552017925607641,552013630640346,30507002302834934255472677865918685,25962752060549764190503218990452959,3723878398533908715133967536353,290175846595386507745562851,35421892403824187412710,374784418815867902207693033,295012731564574974149791979,2525699939344351588941450088685,25962752079892577304352679485509871,27451673835331179581682,3367337155829698736959615799551,1851340786573205404646491160354512563736832,30506011840789485172599468301488385,311907879299243541086212355,23909610725211147211012,2416152838,4026765576,6174249225,10469216522,36780085516,38390698254,40538181904,44833149202,3490025748,4026896662,7248122136,11543089434,37853958428,38390829342,41612054816,45907022114,120960507810083,116561923903780,116561923379493,120959970414886,120959969890599,411265404080424,411265403556137,391706724319651455163306282,33650680691584670011691,31289353326164871090476,33650536567599693697325,394124871286943072905269550,33945864629959086248239,472847183614256,481643276636465,468448598135090,481643813507379,472846644646196,481642737668405,235322603573558,508035851194679,516831944216888,503637265715513,508035312226619,25962752060549764190503219527389501,2525699939344351588937154498878,25962752079892577304348280902127936,25962752079897299832976133247766850,101210296644,2525699946428766109927489311046,37635807919851809476936,305892768649057683332469066,2079965361398734984301899256140,111947714893,86177911119,110876397904,3179170265135377921183988191569,696975387951878086046353748768247048573266,3050432971794649084212494340435,20203726429766389912307142815322460,114094936413,29856974723800339790458176694391134,28558900489821163078034899138744671,27599554015103870439777,3783414369405650210799482769762,461828554846805744978694500,696982701058644127668191337971973557457264,473913975381508598435877233,494455678061052546466845043,362213089491720272475294401758472852007816082185458052,115708039557,2297839181240535331792960917894,23041778044314926414897535674814856,22068380863841420033864592079065488,2367220645020199975997378335121,295012731600610359648588179,2169130895921137032381904654740,2060145022143449308805405741461,117296390357397353511685126152612004619517305622934,2476152119350389026210031047064,2139382855178826834701491671449,2476177510334592010144664064410,113021456795,696982703006230876627884922821027457634720,116243075489,1383073708244919693518825412262765475238308,301056917940763964056211878,24989077512599129068293972283920807,2416744296976998214624686018985,3793203039553154290014651683242,696978715322273208257674721511243397075373,85080409585215455019622469322819801521,2416735832577565334771339530674,291385511383846930658562484,36750364204313750999478,228513546299462681098326456,461828554846805749273661882,295010370147117758516138428,85080409585223917500413821525277938109,278084965896596592349352383,20203726420095426365493659035701699,126291426936989628764777006963582243270,3060342529211794655077981491655,116242747849,2416750342639168027681126224330,113023685067,110874038732,101210362317,301057360662582140735721935,30550979072081988686290,113021522387,2466273990020326973536880857557,110337495510,1862087914042038434918423728600,478750269027835068952154585,484784271504135513069195739,3723878398533872666537954611676,3819501137640591838,3070237586602510439716137669087,101211738593,2198811231504886504404969624035,113022505444,3080149578105511013968670101989,3783299521305122794240196153830,20203548093857361500525246817014249,105505985002,470277161668759962972721643,67797605706495997883648211980384342511,301058836672367999631790576,3070244840157428127491185906161,105503625714,302266581756288517379789299,111948763636,301056475002715806500065782,111950074359,3783299521305122734857978089976,284130628156466261864092155,9817300338970708342938067867996670,2476164204180808097877741441535]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 161403953153531964299707067851649363385524093557162730958958719186313329778791943685375912876175791159663433255210499651585904611539283671463381156231408513013190151676021668869310736883334310707135827228167639546652761725851233604094911954686122019417521824978164648261829215685289255710361021184980898390926824456309007339520490471998838696007399762075103234467762875239125805780815401318182504806125556708758758986575532711787780802221425908879991436987705777624043271143548164205223405238775675394107624564559465866949141376032223066762775142313415773157239978145384662878294476046880068260679466143680689596494687957289374543652604034273577633245283303402608845631894508018045725859576878589801225735378121078360567457501712026619723500737534821596113195826665979687348481276852372046465059774734853346461171916217763338677700989761989386192169320796044658834748023776444519245303517769221556684842440800096408359365895157940803469365841306120870450753853276285680937795092618578337675495360785384600614351452189785662732750980367620140687099479221284256115773868424789926842605541181415426193739725477468008610911928783542212270995825326622482587467281463633033723732244991994500974058563454999631895208888240951690908417438206271443722087129836811768377137753380879488002698215140421588009382524791778257468933034859571378900976419436084955094744262663443268870654069569643165618577021013235661806936197671337018556054951472115636524244515298047238542768828556914000737603227245892411952714613817070189420371883527090663445555966681113505360799910373997298476527009114930385296064269569179182371207283376687267669991343066112281293064008866477378172528795885524382050511925455286629479702344342803240392690199209856573448352564817603606875551736755447590381830138851574213254225294810410443028406947069215132034697285919993179429601450838147111769645128043130339084919428947148007302178669922145135689336228085139427549431730740681718205745134398353071329476174063953332321712035017982907741294301961959006491319817305567137766614234925420542650499017749960778055062570665641489755737851213790336411465133381933134118568492341604359947932504115067082336633778807323068566561494656494088923311153561547952602043920523497693210186904410830214043731677414962711821336886011619094551928876898491474220912509316661675892341638879139144397384922653187852901908341808576419923471273307996953430266718350898331873477035263543935425981783225233129628703782669719916861231531505889347937945790067879274439498690222016488687698342843556827876980283002331654554867357428564672587735021097789331294821785333977316469856408093468253481572775931062706066236325402616146804741194681026468453337653654750135031039983555286867493874158192844701333255579608956712105004984466612635357231216088957684275514415772567645925164777737534906902577995333785713989480884636075387567661614544791324856133298266146508622258751207647150682891467227239252979314057683403722904623051546391668989053338589026680354322024436469089046353500060363198951378555950580136677100065332809355938364720924539645138172900182665561720853565908832849753864279201577341416173491282573078736658658912961282799137524025832853034612284159073587917496957820911108600032623842291339258943704971452452243083406361272586450262430389713560566637114356621898479289394875397430394794269337098747058035387037213711720860144916900480469105915915757957009919378054126344327843398490132088224049703643532804911599412893716430580887318553668585960391989704266282226716977374053832955871229168242846945478555248222306879623843285904789816027094430187581451434305758371311009974764686897457092107933226835965749722187979306207224490946022438009553283472710430405133077381854194660534436620137534101144508006841672720977149106341168076907218541821578926172231097377035666878228430736851666931992733079314904206110715074808195881328845527427260541853195903377487456662340323666612581202136723087469056485493719926356906813069094099538047034072807684555901833462947736730468848461865918545987999473785014625843711882701178267022812471166224001933996387263446902031933025401567167730914006525730409810471477453050549755194748007104493509637441202359455108389249050125166516370665938079195214096695180207872093933192943239170)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [284125610047548079492993536,295012731672674566863458817,2357267556681259363553881133570,1881880445346907620353327534595,101211345412,1881881656486534708601947722247,2466266734841771506305476989449,1733320387077744279796490441227,34536232493505190302221,297430878405763610013012494,3050428136091370625695795515919,24339961177118580650671964993720848,1822452069906183584195434549777,1733320387077744297390018794002,302266581756288516842918419,555392668548685884668290331002590109766165,3525793483219698919142050632214,25962752060549764298616001279201815,25962752060549764298607202233389592,36602664210315653419546,101212262939,25151356598886822673028004585443868,29856974740725743986936144111047198,3723878398533908730519077163553,30830530399284500837764638853992994,25151356598886822673028006196384291,2357267558304590876233798455844,2505862680440595587326104212006,57159562523592106204728568221783953962,3179170265135377921183987667499,16877015031739133515244394089550380,1742383304118481565179821715909416628163126,308312391481982579375968823,301053078063303184671806014,86177976895,67794360144585747121577494088079512130,2050233034920795848607724900937,301058836456188620449813067,24989077542822864908519858592584268,70456386216624323759461067773664432720,23041728506159402222755218484400721,111946928722,86177124947,372358007887384040822149717,43204940494870398008804077117526118999,115170382424,94768239193,1742383309067538119304425644374300270957146,2050233037134693367833318298207,461828554846790351815905889,3367340786149004507199608328802,3050356800613450082208637424228,2466238926596314880778523284070,2466258268521210764347567149673,23041411585044945912668983036088938,30992789678531565930457468298039916,250273620774712451441103476,30506011840789780536677421177148022,479948568225676996370371192,4288379048182891887777912722041,3733781910583041524623105069690,101210690171,479958604479581744309408381,70457359891139638563532955323616924288,110873776769,86177714818,696975387951878086046353748768250269405827,3060266366442401038075685769860,631607277945756658586032111525664624611973,115168023194,3060294170850303987673679401628,571733533401487125740041675792066562626209,51629088833422806441903510367516317521870628262964639837361022,1143519817813162639794622500962392465819649270565016455,29856974723800339231959038557590409,6302379023332618635876083801131582037795938330547428692943,9220421164553555295498956409906290349909333459214575768528,37339939401310561244130,232516745730515901307117180086293701881686425695703317225595180350819496694772,769333374998296904461939979611107490442635492555920383]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6778165779563596351587589547847910279790234845017542991265327175196066681893520273194452524711289919319300481874203166582130129456901348980574439561853912709730714228720364644579515910411153134616011052713633487245550852393949387311390486350919489086692517789343773542154367908204296600393619815886975603897887705181617616615056999208563457011640899834739886111327158122560081695815697379239953994394918853600120734114701234641846893680415654379135459152956555204609269837887484932044716540142394048829975602647052132627046591474487233802703436195634371963956607953549548466873074517553596801520727753545697981688579794375849557663232092130621233514120292812145301277918671642936208138882976395116973600468225820387585451796282792818302662407521391310727872480984163986228853400659884504259088346137113402652986958393292660093751268302977027075766947247830639044898399390705946346831884565550288485604683608604460143674350718503236845649524431930642711018829785215317168806311327753447896413656720282811317191439259032846800725460063743436032542580363498232449317525301842583860657968119008718665478856715016219842769146065925354566135685612281627757463124929615902375183211503030481163047293006567847235128942177668161726987021925688071065072470888529756613664947988068309497815034192165650298119869879343126193946210472096263976701158846488137852261212856271556183188024867012576145258469186377336529903364501464748876268060983639624672838278409937927717420670034247056742886170943965856052969071112931263026606225130477878175889575172359398383879931277696383802414172571974800829396989360160180854010989719665496987229296119708217505791899974266841663228228237188532763786367074083947727574722707347200388122348136243397490497112557297995495650829772634189042971529540819683318286115256119625420615613005783713963653611908038617543342695957073482364777988652954645614842025079793590657618360848406542300294238697310433515121496979027384936234008876146206246233876558915247301964422233808990458219651326159167252566624791629221935875058440637418258256587082871233989981119282154681525312233544866896702893038649784464349925053160671452805345329071573008151034308554176787906934568146291457400449725406253296085624409574170781967821960729514547017220415035624152752147594944319483425409073794904241592656079210448697253058496436672353693664211786220318150810825243775598945569814244032838411296161314701197459229283965520186510911694640257035488895647409616057607245703924343106607806902526051288042620920791420998023117472059534185840518473617150632664477976810602976376059623772631269469778608213576976895563679704641127171499198536878856656032056642279035027893944191918652706114143539797755060030020566246610339435627396307651828074335456770830148461344920155696250863536932796980745489815594512070180970157164157044414993590119396855425970688461021221861016448336817979591292248641794412611556701865198296595835672337200716384171096559893333354627189881015290099045908628324)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1747827821989295870412966774312010400830585,3733781910583005487027845076090,6302379007986182416096486403457357362322009362765521523836,116242683005,1938453072505124126963317885607733932201087,301058836672297609680688256,3783299521304960605267365434498,305895130246645672203162755,305895130246575282252059780,101209511045,114097165446,115168154759,691534197451419366315262964140858274223246,195868859424670205243167887,3723878398533908688737902826641,29856974740725743914825768682165395,28558900509164714169729300489082004,305894982240277149286569111,3070244839271966393151471260826,3763492480676610742045980365979,3060299007143878265344639767709,22068380834827200363113491885986974,3783299521305122776637540635811,3783299521305122741453168022692,115169989797,30506011840789780536677421714019495,285334240503053923020870825,696975387951878086046353748768245974439083,3179172683282165060019737007276,696976717179873870962226688604107569304749,232516745231681186920438761533356003823156893246465999398318103665307517097200,250273620720460315686311158,25962752060549764298616000473765112,102821303545,696982703330828645146361929322973008729341,3783299521305122770042350048516,250273177998602546657006853,2466271570988042082564615312646,30507002302834934255441881071326472,25962752089563983969367094224262410,1742383307445192957154036380741738002027789,22717170333585490824875045145941262,22717170344465971189690463112795407,30506011840789780536712618435155222,1742383307688740362582105116774653260207384,111947453721,3179160593728676871368181159195,298640689452888005488022812,162184964378319173067663356096038966557,374776154674522877107836191,295010370147117773812831520,127895220370994013727906730510039206600894300591395,3179141250915274771736566306108,37931063913601377768766,75638419354284229517629142088375858297025682380128,3723878398533818651929728488803,310731275580229081830036837,80427948944520380696730340090217370983,3464769500966089745066339752767447267825414861672024097199329674958273,114094020034,14273876336316514130664687439176035084845094340,113020540357,86176994758,110873253319,86177191368,3179143669062061910572315121097,2505867511273321378157464786379,769333376336439654918784457961648305327263833572414951,25074949410246674636845519545239267368574645018736042390771712239032439408796257949183]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 824859539347144707036709708953864015121148061085112471875497394224935330436187079147846049745814451666933819271289912451273240658898783807313940356172636941653777003832445107506281737788617565498390443694168487540011527760222195614612407806861846491099396836566522632319743483006604510580313150586929614322329268433454350651865712053278520134894921024874244766695293355454770564909356668672927895028563118889494389848120975973654097407895736386168674994532143850303063668532510240651809683986256724955293778476188158692517111600865812285596363736467329650843351281002193988696664754475047720818859546859475909331213483931843342294588435653408983623133390401062927862902233379840084294525656926853707429109739042132672311487950405246666349051580194726389722642279867815609791892690432101102705505685751846888085992875012234808808812299442870727966318550123277069405831720626162099821025407622384966458300658432961892353830855036329328152431059693702647054936750977612161852983910737360264272304539618748305149346593203306354313444925310361017100798294992916006946667938374178855837833589476791702862345157547528430070478835160592509555985830326674361747733620820267799394282593043871402497501970972329673940083121682170654670181555219418257755077542996626410116534572902987617935292379443599078393561229983673069426156803586921265512716908249169362288194044156826884022652784940936172310755920767342628127265056113912758378343606784544635446155872761312824516707197169997484986450597722004190908653564618103599825423077907170956325542658509330557102918266079504840934375368634884154518303830977179194041670959705491273100223106612064403168394292010817470206710340951690942986661213632828457934624128463250215322107100144134412155322026910618131549762778484610862310864101494830230559755398206157192401726884609447037972493327354002621794806805335122822594363310309099361034330054859488395642325323491184631864300334055353444702245425909988197566053690203766746146922751171507954139369148673248640620984347391357179362033281191489031162711278928224214103164940184647099121942247653981388057144950980276437630151745189968634789032326463431715257384418737564150553683493690559310985245284856326319578028764759632864005129145240033966569207672394369223448831741136044058115967880949255517435450274665076648326671965280364724486982296046819969013892624845014411675749262914973536672217349935796887910559254115857808788434005123969477854146134053757060411343626732313411805079415834020859258206109424095529478437193455226933602047340764299300691026242515773816457902827542178375635105432596253166089691172360496727215611807051758491080187967550174780877362170445586627765385570303408543247066081432879929643962503975776793878348202007708914741982470436635655349457353669590077306632067090952645286503913151142162924373847870286796223316901284297200982634410129644267629284103773356620604902719053053373234317225667908033467396807714731218175377156814699103046222211809684226301)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [37931063913599496590873,3793203032468739777818263033389,213357888426427710587240880756477302326,30993740513196688223500643247036057,51629088833422806040441090150791208419221478527734296794273478,109799773914,5149955410731955238003966694254153645687055877138562376708521354991349,4549820300882864046527025410208304708802713344,461828554846790343225612069,422945496459042387683062202284611883222735375021393386300175718285,249922448552422044946299815446302037905,4169663750920776907672069609364,3464769500966089772005468861302497490235261283525909936522537986856909,28383391799636852607960636368526478324730957736284201017829373207492073454,3853634458626705909378958389318686764215519250485584140709439399655604160389995400808754103155767622467895052471127316479]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 697541888217634746707395928327752509705865198045012783848832348470602494390529847569394152536223743285167830958582095184120609088843391994409568562817617825567968065571816415722491476329148868481133032491985878421445446699871034561322067043827185372424973308449315825085380202566799449894432627412433191034456062444722969623793512072946662072684570657797265763849445696160432111478156631257702980400247195100604492448401458279388475030097253300465517384834325616136980296220357084111358286793494139084443194911652448945915463322627027189051751091787434267432011777629526055869409082481229607935443114384859677352296225785146590819721748349062133681023179989834334583159621489728237427452099840973207187472252445375732222247636186806103978962492390888210698765166842659961682847343577894520118059131655025778020645431282787933072395959344819598451294417248288594944897177393283343621257535928392871265135041176153133259618249750151204509208646717876445843067824281451023690753412906059848101677672899683403892027219539343610650645323777111678206241486056238304414683213030305246013244745559531452778404329978752751090667775095050479016862274373847443412599288172789327108214609720349512347655499257064386589483414538124421881820529247664507823900758180940403660615918750550687798132457153664013814690988250695556246644705360610506706555598161264442752975503949939236304308839492848717702966415814623255124675133187862928658782403200855925371536811551427870589188837635703694660715970949268632167886902351383473101502052615020070894920466022533007663644503338388624643885923223486392175272946632506026810687683801689405893306521612903931309465842960045957107271501007527915822511152832988872499723785473571549209227573972154013151832894268155085566000801563263814966608749934196340722170217610349836887332349497509072854898092038702487574169881570068271071477399331871350101114549622877589228339651073280416712691125391097299062390343981350916919081739986486051798940165417412739625202710235139254419574816800808786816794718019565951203472575179446463107204320432958457133357797119488641724664093745671185082444440216157341999916273461404637826662323459958059390809536324183839519717428485422191323157113121980353347372166325619779255750044669418252183686392420743977047225720801359686423032030946350335200961385399182965962984004015129856684538038114569112036962661422572903223095923222376776302888896912114083083972005429482635600990608275727217068277854416587279028629002652361200399266031951256794614971659919321812827581723540488066714692847343359297673464905272527037007502220263941734672666633011202014538615642129958839998103315361889267882619062315029701502235804752474782747694840679006608982880206472793823892096512867958536272168845536163952871656921380657631975848937165)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [6302379007986182377983531269020080392484332565457150056539,372366714822651027402135644,372367305118461386107787357,6302379007986182377983530132303919821539392755026166192244,24340010715273661904777133165549686,4080405121582948001594859329655,3733781910583041515824864041080,1355848464654430043798363842862773011486841,29856974740725743914863152077510778,30506011840787714231125196656089211,5397335743342004957008384139956039195459459196,23041728506159402222755220095015037,3080149569840360739476367480958,3050483746679072898637832460541,6302379007986182377983531674668272465517741044402175777135,239270126800780247130634770854611949936,25962752021863695313052503131986289,51629088935195569128232310694608656453597410018815340549413242,51629088833422806040441078848864055777348985983839007224535436,388084079850297972158830989,85080896313544063617944993504364599694,105504741781,3464769509603749561820504758887562502163057407742864407510263392016879,356648170878889568489380338,1121993760788380055315411520391215858825278793493335903246976631480474462316721940015885375934772851913818263140209812789376899944646262116194815]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 46426025493993295285337480099146989784299051653299833145174507629578977911436904857054077230815776320971838874295419982524241327154104455626084690913734910193982112265855914732112612613268648396877818412447920446297178466702044495625499694739319637694346618887213239717933214635305682110457567494803135346470748734504016794891853554598087676663548441019026683290027388891486763355402113585731969244779283107282454944642056029687970150714478931767103029011108745690025122467792461840490092485369061634140356066173086650022612661805285824812112959122815555091952578541316081066784537823506861594276457923336431450321321720663074888624110420538816018148004378348787944691015200474850780735077663823580471253910143823636757462222561222960241240270673817881956133480476478680715370770633611112655188271803227677323245368068902985009699732300648080036257455643741989261542228975357386823317345313748557171315315036913158593339042226139485253501801695335191872736004861717524584408582413489676905529897464364057806178083692735531159374535763581789451457810197519964102184664506189508495743263202454478742394236582566278280660395711877636710602414744295339927583046740696660863028691055290587558218221738810933393752806251752418587122332797058451999265272151861929075558825147504514828238557437298774757186882300018749667893948046738401421729265408686217389293003883021094475019702076182856071476214097807518232484534855966490121579017258536950410774026877858964632506014875544008329897338930739965456005104575869222733391554210875603042193132352832224848850005104794610432459271447626030752789493016387373778324911841923893542692370779142426858238258351728072832414515476775266889732543184235558526076282205782424016685683287720775589570893450045023362000125734852704443986672784328229028574937815837628840104782081816877777336511780305450185995472896529954620076447612678084088296558922788322658784268485406154699381089240000065078825984574890321474988864054659492502511466184864977359903724432538979735144470767445213201896355318314301114219241381205256157660239456816875048436141888821853172390292971115359012321933893800983463351694226978576381423652273691525049739378115313512342097172707501779769024539339782908399474985026436479317104279454418314070619161345743803751225763721238011049302468212011185290487691439802145006580471686388206814082077123348705276593951590587415808017030836886713004044187331296573830874381071014369859833823709332783984112123003482076487663694695871048138345971587232931024740671503634112215859207990203754471104757507377859786766908044839700439354051545840386974467742678462027501958328353648842725909500229497337164276852541770564121998087145098625843055835905598702816806657269085658046507405971417996564679513591031395142776607662635777185362247673763679609077010689186008)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [305895129976429694563031609,232516745757480786296014865364464710425153607794804367962078624713318226369111,422945496385524513569774710518774776283815826450067059488704076380,20528056793568072061026324066245214,34831632655246777522784,3050424501049698372594478258786,111949290083,2416744296976998214634350713444,3733767407458171298338078071397,374784271350003903954098791,301057360662648111433390702,10385851611652834860714722671237749,84415795448678549124482310457865509495,3783299521305122770042350180984,32470161148251430591098,99063208571,696973397761173752458366480077895551163005,454574999821002989960436351,275668146031837441188993667,3783299521304906568672933288580,26043881735241000870702729293339275,85080896283817780883480220993607146124,696971400267890731298734947268478200388238,116241963663,114096773776,23909826915584906828434,302267467254038449236810388,127895220419994674564521869248765150071068923042453,30507002209747646145135223412333206,33649779844097590303384,35420667275173707651738,36601258895891119217308,23909718829193849739934,34684040540910610684576,232516856279780502975416220019999204711639223722944623435071450427329205934755,33059484033738884520613,23909772878986988362406,32321614270791040506536,28383405307590192439761062152354524093177877790076146057916186146856934059,25962752079892577412450068075027116,34240472037204135484078,102822353584,37486702611429177891506,470287197922664710911761076,459410703171527897864084150,3723878398533872701722326571703,25962752021863695313052498836495032,85080896402675740690495679971961871034,3723878398533872701722326702781,374785156793719442012576447,3464769509403446339479707296221342202978267665139501441918472272386752,3464771155711325581210292288184367387617495360508082397071306468006594,3464771155711717947966548810888870060793365603175780757049438462974659,3464771155711717947966547115977788464043883076903539104603086783421124,3464771155711693413070654993850277945167512300109146800480726673169093,422945496753401260666892311117932088824220572771630877596369984198,422945496287423842117004726434170714734792283679933757907570432712,3464769507595493896175562592680890388391208661713431652147652461501129,3464769507796581890932581527419980352451558188652911526462987137096394,3464769509403519935191571802961942444792720791175114520245779972397771,3464771155711325581211754771108933535603315257103762514922369971034828,232516745797930578922374761156259072797688881834368552526310321653224181766861,3464769505586649713319483873911886991561773070227286136925525707233998,28383391821035041477957797441772218659505192470790085405476680471476607695,3464769507796581846027212523583522422076330182446263194680753543617234,1687964714027935174759746394394301533067990,3464769509403446339487380625843138400632108206290750258948803000179416,30108185147923100736217,32173968282603196324570,32174472685761461820123,34535655966782998518492,33945288098829181197021,34535439789602838223582,27451890065298370403039,34535655962384952007392,31584104809011551476449,29517817253581004348130,30107896891158669957859,33945288085635041663716,340930363831959589640280805,336094069753274360757033702,319167042423477278177630951,319167042423459685991586536,355439244338615427194231529,423142632894712303955417834,423138205676134613663029995,28383391821036447450663816287493177257545782127859698505105958975518448365,285340291935918021595536110,308303831273901293110205167,253902021312832249476520689,454574999821002981101968114,374785746963422407639735027,1198400920284492276967687265012,3723878398533908715125376588533,2773092083064675681564833225462,3723878398533872686328894495479,67796956609947007405797159546214554360,493256788495342665231178489,493257378863210619048631034,4209143638755366494641562393340,115168221949,475112864947218479671548671,475123491568991181428038401,106577566466,106580712195,484794898125908214825687813,489619974782594029768022791,109799250696,109798791945,109798988554,109800102667,422945496385515530815336265456713767470220442538256988965698444044,422945496385515530815336265456713767390992280023992651372154493709,422945496385515530815336265456713767252342995624030060583452580622,422945496385515530815336265456714335387592865099311901687927446287,422945496385515530815336265456713766578895151329287973477802154768,422945496385515530815336265456713767331571158138294398176996530961,422945496385515530815336265456713767351378198766860482575382518546,422945496385515530815336265456714984424700181952765467999968598803,422945496385515530815336265456713766578895151329287973477802023700,422945496385515530815336265456713767272150036252596144981838568213,422945496385515530815336265456713766717552898652745781827030915862,3464769506390143228439234686621411146249137567930864069579530218412823,3464769506390388469634333125328186655302411043506394209980507996723992,3464769506390143252388862463588714260891029313294300937513672444386073,3464771155711570765527400310039931583278041128442290711847412972821274,422945496385515530815336287236116425527292490941779412794460773148,3464769507595739122400498957315060625873008267323445250779722564934429,3464769509202677166659489232857022718214250098008162508900108944186142,3464769506390143228439234686621409817021141783014991165768071891557151,3464769506390143228439234686621399182872656950029581208519634582248224,30255578934535570725665,34682797512225863113506,4863988760683453221,4863953572553268008,4863988756925356843,51629088788521821898306767374585686417022490401605425786952494,51629088788521821898219653758452374724484713417946364782746417,51629088788521821898306766044384134971131337317448897444879156,301056326636048318546352950,2505892906980683546669371759415,4169536812676645655879899421496,276876482852898319552912185,35420883269812655397691,307094608108371947340667708,272040779628483008852368189,3464769497952835706805690860426671473629343505010119933582602748730177,24795342688717003561798,305893801810869576514280263,291385954105665107338074952,422945496287423842117004726434171607378692291267659339968872880972,3723878398533530386369204689741,3070237586602510439716138195790,30587141450182345047163192283667279,285340734711818994744171344,3464769501970426022728208050462288747346380838188870962345465908992850,302264663006639271734516565,2060145022143449308805405612886,307100217017576215792098137,2476148492572930182314990345050,19554600181095744058267587171195741,2525695107773648276458404780894,2416739461273719756116578147168,280495733139332452742372193,2476144861072528324441068772195,34240472021809630518117,37488252071820866034535,3464769506389799913518389611426195160884465782219628817626731700460392,34240327906621554662250,1742414542274605278140960888175974121741166,3070293205897184004040505760623,1904777179919648468036769909113294915553640243108750212793539735661703007486614384,256314706512447436019899249,249913038346299138246847887147439758196,232516745595689837688514664205014396410559950811309217061028326139475023272822,302267467019816075650636664,32174472685761461918585,2416739461273719753907621895036,696978715322273227600782983254887592303486,37044413121220783446911,27156778182317086841729,232516745622669530410353158471456520309113458619525105923805643293947698518915,2476164203885642158507327036292,2525624985795799388758018595719,3464769497952835706804960109608006022170241662593761792068376735947659,422945898586004014112792735630998226632421915266475625970460957581,232516966707733571161753362623713058643648767669561686889778668188096558701454,1904778991269753414955677083505872298250150976089463064857935433386371231626730385,308312391481982578569747346,32764300128355721911188,3070273862641348312204681223061,264782796933714012697238424,308303831273901288814615449,2416739461273719729718365952922,270826835087190140470205341,290175256011325970941254559,696982703330749378297483459456909171989408,166172485670591416561234960056685763491,297428516934256593191148453,277153449070441320806481346283101100968,85080409565402373451361176314947869620,277153449228916991009379161167478528950,2387020430027524740010880539575,2416730997464582686614689029048,29856974723800044570495395517995961,24989077562165678022353925388540858,36601709328421623700412,5174273840196140618334971227265175119138003901,34535493832798366833598,82955770815,285334240449004164513962944,32616654085183168977857,232516745622669531816840785985188533177803759809427267228677559895125369199555,307100218566825491315858373,127827432836133081481425994562967249982469957229720247672250592558598256120306247933008838,2337514919485481402737951382471,26043881727984345999176293940337613,19148892559436573398894741836929998,3050424501049698372588841573328,22717170333585195676965467746671569,2832520458062155433599218326483,26043881727981984815934859117730777,4549874753373461475668332866597104210155805661,1125473186273193690495435806302118689965776031868656609,2228552013379490587304383486946,207960035433521264924564452,287759176754980183470414822,31878856388623303711722,3464769506189545722053606831154625395525429960136308601594140957776876,28383391789767441487700048340489662053845569429681955354274028273156398061,295011108088942715088804846,37045314008291889781744,19148862837994707823275171015597041,2238421686427551918456736685042,15603934659713772720519267266747833809661597905281347890953164621346699053266231008248,295012731672674566862412793,295010370201160965587344378,1904777181024278397391153452729082499475162357970977186849340510661026156968319995,15603934659713772814879081405489300497359666708206772930961728926584224702828171402239]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 565621101511057502183845768188789181010912582303092105873159737636388781856946009250522689370580139826397105895527874414707396668443871439415322539836489679896054050158301368142675008596398031767896708374834740646650423616984776294778135815065340440621908943074940367799333225956574631257705558277039082482712998661954380758771170112239177585727218234446772843025409269651777490277576446716921350539434330383546746931611728279232253828699080415338137959173708480721448382156289677957242298079376050635729770731988582215636053388674767048000603840001177016897542442882081552003992331946721822583882944740231471621964741651974467292531396154843522310282914683265647236481716974295082024614219686491528629795187081110471152849320257482750294614011475155209506907957853461654216817058566544451515258276846974971658031707866690637942640228640359873670697801831773778598550296224289927002202797621696315056546146198031698629171911073339753311281335036696436586419763432893095193911022884895184006433817599722545868507922762881536862043135808749710003424331375004071902111431408517509657494690055393003258337540334266304715493260598622264393269092520347046083762105673099746640562680211644484442826303215434479760779244534754520082682982874852405942062338186974927405310573404968276337348362621074006017309900787315994267205577823385236146433921659701401327268671439180761846165900403100587290531370032948831766766059326827911162226118906146184009824469046141637478512749391047310139032340116704986686853214326264703968237507813946749790085131154727922843622100329864403424288796579823123893859244712956797197689333292378160049738622885914274107752899667916350970745576382250513799635473646159323150668772406401253377497192203595779889072251372743226490656596395259710540121368281369499800289218410853247452523645938307534529975390554510037181387370186435717264641722568276553115762623683518634317783125213441939037061581667173912849735989191195483483932190015578317803400802363607603547938810135404261822572819718915738208448026867641071834364491065278132185133412472834563169897341990454314874152034951754900470206812463813060971285388425470769363909548603135320928174717637088073948984103176724068122727867866148180676269282679556121860523573123317919648636275484559587490843409255336509600832838831145264286141802941479692474395439907373637738182645290451797120042302729600737543877620586367343843320306760052860600655001092314655511835913455840341736384891748532720861375721314048280524983091759927375952268126255293883510516535893254143571633095076237528489607666924240676382077770394813303828243658015630015608953002215422611432722678176143535242089574667216458880074198409644170538428788486932074254824657902718042788342850510469502553373935440062290157801678719720997460481531970155191321280409983691973903100360267594112256348012813817411269087770786631364607071074901212293626993126633162553743741905946760583165672795164798982823929364053068808560485767146175641898956238524974601788020706594510856754708484631384688337949391431559323649874603533573624671231500087397891126291247255252607746977600161834766583932499504757428421307683243464538910888198159185413139292923537055016669164498707653869590172254499674384185094906099363947647264949022043110366675609328650937278855662791828602852066112621144945479765890324378493521023656597231178078702507570642028191695486215992823095985838153873153169180029494037778053837730821322987505875052923538609569612053085355276210779782639867198589988373913856620932285769459550368106389760194745458383181657464833091379962761746229327917669626684915938146591391509058914588857473318716589603980097521145917419960006741205877888192149447836254616741381233236208747789649665359542238706580387388408267307162105009252191830421303964467453)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1904777180140841385025011758703029918684096461359158851457182675561740004169260034,297428516934256610371116035,307094757591989314265684997,232516745379980640046189645938720387599138919664374878234423160941797501213702,28383391727230634495487697637499330972466898686156892536502040015806569481,36455018197933184130059,224885882604043194320362508,34831632655242214120462,3464769503175923825000409060342281611243061336241620568996662542769168,35126023839124121132051,32764840562511371803669,297428959638095568348847128,10304662541236600580203819610643482,2357267556533577324573147831323,28383418787565133002275826185759752170364423170368140235499626814654815260,29518339723916216671261,295010370201167567220513823,23041728512206245164304390127393825,25962752060549764262578405214034979,28042438110221288938555,3060342529211758617482721500221,5397395620408969733193057233077596967095442517,1747775316915128980677936634074284507208806,227305653569584767202827368,272040040677724198036315241,290166990302589735440489578,290167582453918325531745387,25385314167316786224237,168822178809387606603971444087015480431,28383391763434346276081430850826196014942735081003403237455380242762734704,2357324384901662488107598421105,14929656121781454110424799922887796,4248723863004630468084084710517,1904777180140881852926022832314421920295424046833944274090509056431927033959718006,295009779833293012843764855,337305357765055501694082168,67797605706495997293460516603259198585,2003698232086028091747653624291021519002747,2436561009897618968197820128381,5709682303027043341339262131244037075901127806,2693894148418124077380078541954,301058541308287839143500932,34536448719079704206469,307098446706524521676905607,307090477604956506113711241,280496766211043776005381258,3464771155711325581212850897336931712791968020728299727187111920442507,25962752021863400093087530717977740,305895130084535885419650190,3464769501970426037694716370501457785480532742039711415043249434172560,461828407020607583086943377,5149856654543550161683992724341387257647420915510355088554293553470620,273244834714925284021345437,3050424501049698372593137065119,23041728512206245164304391738006688,301057360770741099560049825,2080011867345974132072969990744461946952867,4050661917871631396599383661733,3050424501049698372587767831718,388084079850297963568536747,811318242742929391389610644408933102918828,232516745797930577515837983027144108050256911520051138625809279335941236759730,1904777181355562248365977317526164066003506955122800463422651961240037763645873334,28383391821033635014784359291998634343310300344157757965570199096799435959,31288920883831541243065,5620305079047159135321445132250311042361597117,3464771155711717947966547115977788463475975608001292332732563747413182,23909772878988867476671,658861770069454310715328574237959507877057,32617663014660034665666,374785156793719442013101252,1383073708244919693518825412260563230989511,27599554059083795340489,3723877189608053051911195860171,696975391846130435672271264922239427550413,2227012519653604516969650643044061765901518,20284568800803837126079475362962641,30506011840789780536712617361972435,224882634734066326877936852,299849025120701881922100437,295009779797257610433043671,33059303711606328696025,25962752096817538851015077942566107,24989127097901136677734560738090204,15603934659714104125675195966346329652957491403395468936334947038420241832572739296480,301058836456188616423283937,549939509884731427354822205739844720663780,577178715886279451109385750502753301634278,3763491271455481086042254515447,2228539924121150308230227041528,3179172683282165060019736485114,696941492232277942986023552320022304398598,229723357652873638582656268,32617194543530491059469,28558900518836120726619945607929103,46773449599642536651144237882117514075196161727766,422945496409957629391211608161480629656692094738706874553380805970,5709649609331364317484795047654022818803424597,3070233959825051595825124318550,1241439807803091176181706120439846830874011,3464769503577364066987198772100829226367497190307995948069720597372392,127827432836140319370534712168292325178024909480345264667054292962429930457824406293880303,127827432799070561809090537197022049045946462973267075088282185096478303252093960840977919]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4602256250916993762294718859078326170006158302662823294047892025825439155421388440349935979864979545848482052022155653367157107286159241601095556061268319592418555783869940947976881589777657994750433379973449666951224066060618391644974293989603128152333289194710284604841390704525119693574945165393098436354923137347001964155592042317531347448369602306633340914368817528969669530485446046802056629172145091924411171469049542813991889102460810926958662926928531047324324686546070850689944509858796613766023292992711136944471715843239494556507381881042127685933067768471502128713557547275033974339281323621126852181472220105910059798289221317595049496098000993047635565401046731662978961547921953053025558333912128382852780253702280726201872271756610787694367410876288298588293692074787557356596932874129013578615433994784726668163298083232659652923336003116388222941034392051774016954502208045309129223621544630882688088113664689344803453948008078238360137444303226915074242840594233345434163509969825191656710084319918840031182938720904279907799944829080021908058920903240696213632136797019525030779850166427723825718586941905994871357010317783040671321983666618415034125241138063110153506679117923953291134831261096420423947082863879052602428683281541066236937237090929951968692893821747916420617173392290479268166754489808950594839597751442325311753707224783674982228510935068506110522303875230017886650618147906967118389017423353052150096436763063307880892281703666509526882711590434968779640012757408402991957287711020329767562460881732539179096300386141526909509346863021709937425964793535533292476094329435905905443752833947752399778136376860555792985976253614399120304736492918262176867157121601433847717042102607803081335132324471928882150931851746700947512017025827063100591957409382406382652601168791156763722285364191154047588710293559080621630258228630993935129387964908859714870207479607278739057624127816416171762456061756746916262352427415570094015995717426868239666821801740839933175576550989662312694414961687619951016709390012848268662825855821002382134130954142413195894776572520740580334093528852022658529896180324472917314747725071322072356063792658964011204201582375277853717805555608059725097687894204448645065284114870196900665837642070564276421352956242376927916166398480178541564665816100089583316668141039751439729263901343579263858555219200865057965166649477403403071034627081049605158879365735341591282148739486756866044992377438271469071665900589138652475049584910622445426336843579013186596501946653734955856274879076639620771663364613842385316172650229545250928394429283763188097251319302384071036310690660052494390049918610268451165517105013702188717235816250182183149600713484738228173220095635049802914531586069220591470984112652468746627956356294049963996404655815161710615291449451490761739042317812465672482977559783112542942461315116237848234654848332692123412050275581654029847650785895229141767574370374748571704815037628156359290805510435966409637316439317763496024108325461888243649312195187182437149529049908167715331047112458551940824301175657335288659738383780819851284509749789766399092512307395212425066824645176502244237929401)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51629088788521821898290432491664276719283254570608258083364536,3464769497952835706801306087900291864799442557821131641447675962760890,3763492480381156539303864475323,44214974365898902536844484252674918008472383725245,5709649609331364317484795047924269582771232446,2387032521352242679496432885440,2416735833167915194939288624833,2297896000754165316753297776322,5709682301693920647491898338134494794155171525,85075865751010491825319086883372408518,696982700328477381936731238784849287093960,2476167837747515529981718929097,3050406367162404153156858977994,1904777181576633835722796951098894065683415333911608820238142765804373178972020428,1047162329732953093401587265394170410409847363042707378187050260552180468554211811607110917843,3050387024349290319090063023828,3050387024349290319090063154902,262368634679266714182950615,10280484773196678802038784927969525600281706550581042803495124583779004132580981072001467528683230,43204940494870398008804077116720979680,2476167837747515523384649162465,19554233678300153756698561294376674,25962742157029450015565003040399075,297428369414349415783276261,23041778062448813709110373809430246,2416724952687964710671736807143,7601558050696443016214319091137970288889610540590601215725,256314705953921914972577518,85080896353158139119080468975996903151,1742394605801769922833408556609994625031920,696982702843496172789538371354309520531186,2505891698054683772647979491061,302264220284781517201022734,10225109599637741990550980380364518357369782053277582630754,238184952586128548187152230,3464769506993014756155723381940365141461907737018400926097021390987121,127827432828729625659373445482686596934766250574326502387436355919419375425173480979472245,2476177510334501896364500295542,278653098119113120636738417241037430205910114094095685984718376990966631276539,152007634243074472370477630589213712275590832201727]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 167082565929637599071557146893849923600479035298476721358036350567428672520083142950276834734465738912774320634151471845362224034922238101144679557500211599843212989461706444245465428553923541205701342448868369279772382812373092951874886377789137401667852247953216946225950669425578882758408448426295811822437994297050919186389113757396729732920652555137899971773263929314003058376407724846444834982278080433154406637367688408690171055042808026336083855490473089102510066737613893376009829286643823202422000868162902735425267479076532177232449750475919412406010233637793110377986583311101148799383975320388848022884215052342975814964122576647300257269738030213911600886890877949505253196960336905866971426951120418345044789526880029472515378042728845459019517473125603172851762798538895015985026665062872169861835895251288458984867901276193428465354013385344427452596674191124162948484708724093866130628211117637422341154627804662410025206475700080583646562630336116204215811348527616356129573346028577593250793973066689820403355273617600252771480990231068863274164763307942888904310956020484406270064763531429428583340742052381009880461843136526361976220618670795102288761939527890754774835880474858503159770234900707072703267968355781201236727909834222605425601697828877107248138983711700070932245412085699875858432691996889554249293812921150993978250951453184941469285780753482395424702805689103365139713487587160853393279760149618559722442541300861990010488520699141115362336696296029707605976838098688582854506760960045309394190879508346816856778262136217813449126475746000156476299414426634078234492819265815614759209972624562635962046356400704695000609552059210729967829291386806023745224254283979243357282501471418276146262916463069479518539934482840566876185680928224080871195391380915267193030130455719108385442842356369443747688918422405889677762074798280942993619863394841136052317496489132513430895908988506344992657599953281225846249113605121495910581517235150165358747731095412417191635679502724617373433372623876313922915881129489791715173709573405634922635987885529989978896221409638281313315749859377531371222070871909920843311359752297013925485528599925536521640483911298806547548831085121207271485328301764734300757864649504169870655834053490408154879914334483227746987675043549830595848509567451052115657825496445761987575750015960217690863792019105695124944194638077198912568530182265037063279103511099380149850956103935036159669308065676468064229650024164855273363254162018623975808929559656029557924868894970031427049045555738174230351486248769521883695903546100230156000941257030595514296787416324363847662331876611954303895350789067034320351279285412840279752876295873807436985612266353589952001967729080853077112449148700001014701882417153177268377072236679873718568855901401134495306701689433098085622919265168194247538266371973857957746386924378931863439481898464737397232115362355047561587460800738408669921320)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [422945496753236633103110848101257293789763398890766925180057853966,2228552017806835285576793923600,3464771155711644358243186014226371885441669151630035268702921877790738,25962742176372263129407868882133011,25962742176372263129407868882034708,5665004573425161177170812983153790784528588826,302259497323715728765460507,272040631477986096472170527,302266286590355729001455648,37487819466748268159010,31288416254140858671139,37488107906035924115494,3464769509403519890286202799125484514417492784968466188463546378919976,28383391821029617522554139893184449035678132831221770830686786385085374508,20852822964247396924877779189243951,9612739953589613098244354212054445662562866041273566044213,232516745797912476965192501326664690804446929332619487184109745225912911044665,2387033729982914386746694344765,615300976753017211059428764651775691268159,28383405307590393429616239622376341487743238104729400336361578658224054337,2377054043947056028433671004227,4558181615811567685,3070166259093691409269766529095,295010370201167567222087752,28383391770014757322116716602316884519591237982836821859946502034480341066,284125314881608709078589515,3723878398533872664338930376781,1677080336669519868837818098543781537783890,213351479115658648808232851994165289044,310731423983107889223966811,3070196483124643542324197761117,3464771155711006729338283684028359637008552751964929810874304222372085,696978715159736605054662801764389818605861,3464771155711006729340476025769004553569376076588087231780858515857843,1904777181024264938810182591606993209120059988491090083478711131451066176483795380,1904778086643853994513813515896731446998044897513257572322403364029753694744388086,4129996470580730654978179244536,45941448008877823970792324960567102431150461415312803203299720181727535615]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6312574224999314815936211696406254834202831516648181126172344713814403340600350320855029279166534345386251976588017195779070393700248561021427609686280884864653290682804482700961120428263769478160763421101170929220557349516756488729681816187839603693088393228766776802234787719179825039528686142600041551983926446938748249014687205945745544533793661805500425060453577366587690367909993445170011355525460715554937210192620396309303279904533734413828777886375001137041687256107355808277349469444507712368325661958528478539267209550166669681315807876177406536680690081594605903680809578064564964673208940118509933508675723245104939573747506943880611225444306759764634339664900307026955404303396381405476698729444670723089726237133703299703777043926495573385975091357368726290797189437225496515000333290305967755432645205683922696403267500972610982895327460261731019481838714327008198078021511060322756123064255239029297421662347488562636690331570504668853689883682021641335152058995213496538660631832952514367080116346128817646568831539981342935814165377708123150458392067574251545803073041245739237378722030113631308637857272731130547863121969418832117996284236628606293376406403406937359541127039772154848539394507441783120260548550534905286706670577144848814034569452650872934606123975474311080055351401426293998473880147865771181775440387195039535047283891321220784526495780194089733308564726069958750466893644921918670877589838975523791482649962858746514182324001269269941679412470604962117565087542825297347693356321799088608531912521219880198887558956455317971985412424277598068595655129173235459397880367410579530814474718026057815951582815945302608616122393936260043385981704558909587960921084814547970323344846217290991880712427605139334564504783583319501448053793225662348817846157531328542921874678917071504888669539919097209254376585030617995210800715527834636901442394619693882721663058555812881816287763812441574395486080847725230024207539325807442231636725098819327502912187950602286625422311939438405742100621043719495373870965997339222943554304817025394982854296743648508693937031655674491553211683255241782033285119593198379682603752259547045978395479510751983542975514765270893710326783395301032197135760801584284037109529145175758326052579045727649403739389056600756351245078552632063262634433821143398157332662757384250271952400473161691546218507624558436982567699919163208130116389028361008144742212521270426689807307028572881993523575755981893499491691840230471700507221672017365945504666221771500559155390408766174244260877598876010448419283579826097464343233482953067667015547518512447886493629185230681532376308394202200517228036537258221562647378040555938581680031901717585637882127966209440063780635535480577855875720725033082255308696428386599990029562700733368308204824737389803491197490393096926404584656621371933509147100949568670254879237554064661268888068031030296775253525983596842218786948621455241949998491060988710464555468084)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [422945697718628751139927207517010863396195074608879482894174561014,33832128924828120125821589575049975,3169263123504034417097611059961,299836922110807970709152506,226094366260204621716726525,36601078573765005845257,34481304692310739782947567937331978,308312391481989175639515915,3783299521305122776650427081486,24339961177119318538453712347702031,22717170333585490806856248589951768,3723878398533818590357076353818,25962752021863400093072132722696987,25962752021863400093087526690988830,25962752021863400093087526422356767,3464771155711717947965085614340457560882290476827002776496063835448096,15416473566350498960768513977295651,27585225980556892053241351174398756,32616690140372225663782,30698553024673011180328,3050406367162404153155515982633,3060255481682175350000681493290,270824768637645866464060203,307098446184188333862724397,3549205980934087470,37340443892473248228143,422945496361013562921013884852942367092207352307484767634418737969,35126834603619243172658,422945496459108246601040451897015930206918339073844837785753527091,3464769497952835706801306087851287880892837956792723438459850639450932,28383391816098728795900252118704346361576090085764542537627591801167586101,308303831273890294772245302,302264220284781502705279799,264782501767774642820326200,372357417537512892522472249,291385954105702490733388604,272040041236183747312165693,513811036672437910421021502,291384329711228145885455169,454574999820965605759787842,232516966707733568148180460528665731159896695025381661677796532349874989867843,232516745622661301882936005701053456870617243818108060721816318431911140565828,3050430545678742395942117090117,3723869935610413561351290266438,2812711000024906160495431033671,3783298311641415384663353434952,232516745797912476966026274686252123279932991150023488255081813214083679167305,2812711000024906160493820420938,10304553583165017636569135665095499,10385792154261403704605976006796108,33831970449157917228006705197622093,20608176124192823071773857920721742,5274040587752291319977939710026575,34156845569442210263649387090322256,30506011840789042396628126946468689,19960248367116178744670220459287381,84415876746671973370733302711711671126,85080409565416877166995646704291881815,206050379892671439265848464571390042968,253907698650631607918955630976775791449,70456386216586847059251190246918005594,85080896343200216404954926920842093403,67131287827721168169719828957738574684,61151628056164430698994070552520237919,85080896036191086662180618744785314656,15603934671475784274401365754447273909783246405262090782342788701788114339775931917153,85080409288071160260177547784528470882,127827432828729624775895988262240388111182692376577676860584985341993303862099857531380579,696982702843496172789390761326740383605604,2227044420476902056935878351458190743511909,15612209517943605191394862202922440310777488230,15612209523925131172426983630989572082039038823,1248182324174529051580930222212465619796093981994132328,60664682252001687756168255950697324383790985523155014730851186,305890702577699229794444147,305892915610443749014709108,422945697718571877534372031224903072270756383915063649862968845203,37045548195469024043925,211586961295173613380838294,276871612173769171545465751,276871612173775768615232408,2297839181240535281210862248857,2416744297419774144188359549850,232516745528298197538892233654534784943011802699869950540740598320818551694237,305886274782577213576651679,85077488393296385530404268844738585505,1677068371670753600593998911891938563761064,2228535090779325331316591240106,232516745797925641604841369740997317806523892009532629277871575174835382166443,2387032521352242677289356567468,1904778086643961872147087083963221008640164179878454140684417602615093298893595566,372373504827760416759915440,2505892904176598281485359752114,305886274782577214113620915,28383391727230634495487702387914886516886047728874867021714086397853213621,2357267558304572857429726274486,15603934661522582430011528893871118031273382033098841971125388694061388185781471552460,2060180080992452322434877006798,310731275904538836023911375,374785747143570796686549970,948204830696935278189287271389699542760256317313926544972659766493445057263593536318383038520419698467171389187344486205885844758221968515015679]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 42184310955128795795388952855967577466384627397326723532677729161081811468125471369987913955718367272654030998264364867598425838233546769840662465101567347053884380707156401363285307634371011484371563185306262906763646697616976920025988871143352944954339697641351573413618925731645628992865252959723745681498605492106400248886521411531591343026420980025486804803649646162970379061569294687547530365607417660529457980156780797081656653549538658117855268105412412984914670512353573565477287272817113897940407735768830468154972726258900782052551974099137177745603091417204400605597156708773760991885674580888593854828255793720920267178221795376526338537346193001937719138107683260742637795655807125205653832584205060368096948109354809712573406181526994140768541852469996215526045190944804154661478115496383647259416854579742793267515900134061168278668317932749043686437875297819262275527501809560110348235028081211613864956357087417556730663944185074749035327359614857090634644522448205392487910063001465695474442239625531948320338496222879548706103423185068655204039356106616637394173607215750982859128830894433175475872020207677578536447614332624003514106555421057800686831337418195934582101354803320594364182655550518410394426658937014704159580397500588958733865876615145441789438217038222971181299916051178045808594225137237239320341257559992926507367280352064895865901262103054647865757158243662096845449643100213645604535180737177028117596627003740112130301673782475446014505114669531908707086226253549118654221024140294948554271932192775853977169003274235458780030536180050719855981828323762481170738473518175245711842020138293960125812055410464676993874665435382672138646278079862075974106652857385383144423882951084360125486195804930253766834598525693380741139761815552322034471901084428557827436390014052933652412839900588846349335864215120409235203622968522773853211576871270153179402653909898982789730039297382107066196916380162177214321350930268888299369413769366672347363427380942965599200091809030948638270287045420750384808934552326823837127164405942051139363249529738906609699026924125783642992740377051845752060228655395381065345667975856506861211671203821837034148976466808979982677987305106305501429604230309293443600784592941403147152390590718936974030189301766180287341680159349013768619944728194871116646930191199520442841688520344828769925186776245307660179369985059045503704655564629517372450566076147693442327239468045044358488019559564075138850641812485006024141713915003737833501112999918177702571830127451289831504635505999342894208685630064695400735764621217354134420790971300306736416589923558205481210492711813179786391557425242190650560937852506769297066917780110412317913073820538973203475060190863249869102346909727953691976522701609956996882815218961046164252682920598023062801219044789657149081627562926968610484279238734021887978170388243331254816496166518266873252372615619721296649678529945094344593069094188935235216604557687147095284941496532594926836419359553272783325776979823962432792632690113518908031044284039495476974130047099029339132051746252182970263180019450740951006364985740518866860192990867807126639019893176732831382943772537365968155032978189424615737342718380744753210059590963580247148987136294952333554308646880)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28383391789765231334798180758020221633784203745618809812747554143760983060,691534862065506381993547226121776928302171,232516745474320706924794519687551526019271547845140113572740113674514293597306,232516745595683250447295346888150227686628346310822501060049432863660821095554,1743228743095197694121862145203,232516745029465129862072734255104479788528003417499191953666888561885283525822,37488107697126567355586,224885586339236509943506122,15603934647044926721900295319098516813230185891815715820566736347784037251532515615968,127827432650831358065912987216186437927981188908188019971108495401323692384252699486365041,15603727128623652900977916331780240574501494956281728980932202835254709137044944102826,70273941137855107477191933777417287830235753095489374930303897452304974783276716752163873968071026104,127827432406269418787481966331909747467922160817159359404936788017715587428356506310845883,1904777178925635231128921090612912901222407958115192539220562341202243417069757897,284121477454383237738669515,37488252056408372061644,461847149182795861154801102,232516745474320706924794519687917615068786838622828180001891697947841902945763,70273874335294812765636788230736630279771772201858696774120391840756125238353177744927687514692429307,51629088887308372390129609677094742611154342579513314702009855]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 25929404801167681249308442186418268786135665367807565642763656132445139539070038652723188359603603739650866497246967712395927087331245225085311531279435120848195221765540885792111543271377621485189269874695328294347355835363623514837751357226996536056779427750131024015247245403548669742207342321368907235029173530384537668903446173305957261078716448861992218518629619146526823125842363118419615291562027419314511473901121039242915416894691511866183843089282164116738337014160202984894267728560534782891175077657105227005923045510399024014846935701383330936073053139626177340348750753000707786659506763004164516436349450529574730705283916324267275831824986406900452657599054280351926930324337639355755263136262306485786555431764936623504659304147134187428533416453654019563050510319574264901885557380920613450739680843367797587929703247687980367221900927195177810596734977189610853660640737533886347856622493618250619757104208924791117675267374436833209926338465213660732376386242370047973089771526308296894975088345332625635104582721287992350170219685869732321593662655260169938178150252665383977138597509441664053583649707557768872162422334393838292703882863259095760876591719282010713793418916721884849875054546521344717037070582512530309551546117087018952651604635242496079439383293203981570754945143714621862037494685127949618025613216990607708397925624462633086489891047415332404542955700507072522612204693551166186193100860558532682720035706684828862144080084496101872411341575627878879666932791752891803192775669582376757102328042109852905977189472102039204814949969568973529213098290206916449918424810404450220829207517591742371220122078627999190783998590510523377476944538834119422244642206975097317862726450070802341038884261208894233600463499448274101628866072739381352272545520164051746804900160795018251258498549422245001394868912944780918634388121732847951020729249806080956910210794682003299466055845624736474294419103856462420043037990078430280635921427470457196068268140388242110166169968354117077736945736491410629963925302597549054267720773232245000787331842001488032728303817601167866573270559123358527894732349670927608349757083752686151883859141900230764552669084925591911519268736821170439924946230520912417224926479927311473572953949910329988114732410901957419421946193280068309341004179218596432367634338016824308683863537434329496500881622660968087857438120280424464629029177054215367330290878687083320837952464880361340799245499877055485652094147779020267431564438906223845217516727419025723046014306534324505093305331881578422856647944880817464291688451987561649342745856881088258367960047783447253600569135363498518053411893875222521220115567306456637579751854959110492965233574134837960107918732717611424365848278586863191834730178159354994339090183769871779757646678808058159638798761747364126825073507266663250493614595433441692131059792152528410436881649481)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28383391781533289419530581016546817141023790168055964957199413138531558952,3464769505386027660069727434240639005194296897229258282434024774215221,696982698705854903083654755735878830335542,3070244840157428127491186435643,28383391781533289223365163647817278796394331921154042607581443168335046226,28383391771660261879437922644605712627823075547317337285479810571741079125,3464769504581700344649067828053692510003652842082724405317841571293010,374784418923954293264590676,305894244640800547561449302,19797890041790804217986280237180761,290169648056909019190175579,1267796893830737750308275660636,299849023607386843272226654,35420883443539787687779,232516745622669530410353158471456520309115453191685529029075134266639165335397,2545510612210378501068441560934,3070233967941727076852239116135,1851340786573205404646491160354512563906409,10385851542738602906435041685710702,14929656121781454110374215408592752,2525695107773648283055474550641,3783299521305050719057461847923,37340209683300512245621,696978714916476429529413804364936370366327,28383391727229630110149228931291372225920160474573503431974985013874567033,1904777178815436452417349363328026805430890615367298287948729303155735048670324604,24988770498633535441563695809603454,10385792183276066169276841876662145,302263925118853128749950850,24502408684908899866776931010029444,232516745797912477367834345536961254830624714892617353726446261137646700898181,305895130102530490840786822,422945496459075312391947992867547018244272034454503678105030141832,32322569069099636369289,299838396859524362634798986,37488252021223999973263,22433835080338885355409,249913038346299138246847882733287090066,35421784130494945863572,168827534217347835416743207786672629653,127827432821313502426561952116709280684654050613249026302824800122429944603851188759078813,46773717399171625735843722117222749611707318445985,169496854209695344951338908558585833380,37486630375695731894182,307103760629918017554524072,290167877601823504884574121,290175847388020042164217771,85080895838109799306237440359446620080,308310915688318925056419762,15603934659709686455271807526744271420081671466850410598179113409141506836509959825333,1677071028746471554613108445519322710714295,5709682301697571530745411503067556399972755390,696982702843971547809843369277776825296833,15603934671475784085655407797084625084754505437816497767742497536554223326558589724612,310731276337051519041939397,3179132788434969867679571945414,85078462147038648756967722251363067848,5709682305684200832800769234916936717498820554,1904777181576391110626511025814089558681326811589775665444499208841236509233162239]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8488116827924567317150381682454386141223491242727241389917178475200784920218578167230214641919091046845936421776425766343266606067956674743117802623602744281835883072671251167519301544889875772486137923185785083975290779722698749875516797479646305214629020817707886418287559224883758070576885810277042647549954167893644201366163331881794369339716764793012840392892463699529916564902678251728019459909957623023251388226259910129979362562095662331362861205910980975840654643119050015323811299524221747781848341985988479598052232465762128925111069395751318348244332649332883691145987125564608640383085722327358097602291009960201256941321349252022460675472497816362633187923759890829840232315306324316620434234306116887256538106874386210258428338847840892601355922554555725721113429805890647855242997979005094613555076599001338350770459952561791018626784246374328260243091134223446439598750055360129916278263908334378702772229940464666711711502628925171713700792408442886556920860606022379863155727903322598517159281004564257313923816547125916693983795219425357591017341523242322810240984953628773118357250361647541047792493400916776339846006567312741752874952466351027259111661949161380607411211349904925528808270508547099514006815660532267750111618702163845334973258952190830422423796965512978049504875913328891494278398862905409018672316400472694264275127062935807464900278455024842184319257826307138623772053720625644227838616952279683158068845310219763925484981306538695141521062099367256950519066982086981527098216412981577730365075656843841044923030092525595647253635007976767251691386512656790120815306922154628952140443109919189228232550396418355150651611655303644829909725078829876491136247432332589762522997662179644910419610735522747243464036806562591688220960459167078631751421555955740179508069310352168474171682243090090403188396628647224660489507504062115784483845820849661476700037070895372679457198337837162740589768367893248305140691125517147033686231279153114247573019562111480594110073970226511754038562619302097675726866221271482095075728552215944525455067038838353735954396891149308351930846958711569636363230029795588939432332669313861867584881742827044211459536517475693570961075084157459159562994820760261107037815031501874509536051064015179263159210011355645682843896381290266714719542767421595726363917180099271365998699218036381306993940826336238204099998957386367977193066160351021221662484461918414999490546777367263434208401948974258018815060049451995148709466303275207887847372730129183992377833909663422433626835006328291431299663660316665914050311974219012782085175871142371653688650062189244898637401028686591090958882543860099939217689953832450869028637854421860413130900323419817355120887399035500123352783535944777959417932852358243430142427966428246791765520675494408872264298311543588313554336417144071073122303661424658326096558754668773554927220309110793221825104926449666651910729833520818746795601593267723106389403863107769022549087413790354813690079907432721872322457961501017231754355303158960627408)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [473913974660849086315440130,461842574390338157274933254,25962752060549764262578407898851515,225993748123297664182642430146966759612,225993748172820101457336099659630553277,3464769509403691571690954724229269120020248423547612603385356252784830,15603934671472249987073988648152398381164321357281188287990164976151308423868967725250,3793203037191682791815397779651,422945496753344387791731190561456002386241978154169207986586560708,305885831898583260891949253,422945495355585731498713826943119649754613554529384917825474635989,2822658041669001642297349122263,85075865751010491087161078162454325465,127827432406267609536087633266356303238076009785458221916948633310437071119134294331533536,1399406596593901547714207116681291455801574,10385851600767780207778784365357293,2545510615750189549681895647536,117291216078109976176502473889833950878351554357738,305893801648711407458757117,658851137381501045643901220359262499056126,51629088788523648864589088873789539585520352014330745997076991]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17853172989373281227882871222729212863200408735162186672480499244201173938942785229098718376175561376454202971371656919969942639390993712016754873121053534831042807403838119900424049845158952955503752161966012929312832345920616382705591176136027763036662054685340583355791803919379294566294131017962648334066856135722195752363258434397935164326252827904341395534100090683773615390011965278740004205542715184699069667647834716901836884107316231754313555382874211045999269448976831482308205307727421780765372454399907826734351170386897105833393202825356138947791138097758599544309883928573553643370451637627090571919230712548482307151264545334811108369636589986088796112341847719477500904740325331152154500635747858205964710716487666582523077397272898854808447047643790276952357293076115788607436993568264173770406025783212351715419325409584290812148035841154136752022341666046613351942639567006538188098972755695926271587511222313007371180044926041597390038927021405993946487522805188786500682362488826686992646429611299241386522737635510863114748993355998473938300079870828678084701670009953312984887269136156415792487940521655982604431923956128173446409362745435230123007457649855330227886123256206813827048288464120920722592458806082844972014539989254207094773814940578929629662067959581491932290981046964988249234653690338839679868166025080015889474301634528579439249570102701654398771214742555414799218306439000863961976814613711789438492426399076814560164422132841324681243062528183695713056593718968503321820294854582096214419594440036134100690521536011543979521572799780549865619405837401714926128662684627529285376659754346526073129464969998398463750854807231871568165498339006571054464686920073596658494543398252085366802641767368032471745349876994719275155577452913457756513531177101038108924662220726126725198338333449283003331474467712005726998992544305303334837815253137444904013251904999250298563365378597726863861085558212181305775587238446788249042526597340578595571960907808515405061843126918166810105115900025573683704359157491822992144512925650631671907694686594384735451359825559549367398757936693658963279308106545666414995687503130417202011523815489468738800594697876823456581249987508728998894241434720552379673359453493737389519117979938803547254954864518850872367914183336814413001772962066178241522521983707579541223334368680637148524119351791046730950005251491278812426431101410451992367277772971203919915229999154684254876174317931739184135894306888508078487083055057271253803904129016051833480122073524279813444244329158094861579867953558854633526158699415919965975368363113681161079415571225302195992705154136174322938200849554600386679224746914625123170912321386674122159312037156014838926033361663737529614411570283753062088627337558914779107055180230828976080799908766725771687219347563566312743953332047357)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [232516745797912476965192501326664869237631106931279696546925895007346415806976,15603934671474679941061048010197252414037455791622085495485101823346786065377322248705,9817646992406181923368472708721168,3050387024349290323488914844362,769333374329236476096640590367601455033243747632917195,28558900526089675518206931089730253,7133802972878187214,15603934671475784301361312421082971256745656708485092078428450732712991949428861348561,51629088965126026534562983684890417458923667143398999085460179,232516745690000280262146778571456809421742445640928261847560303198477250112218,10304583293725960377582953639684829,232516745379980640046336786470039564453031457797854661101809713070552858405600,290413232182263237193257294089436368685954788103240161026811518604532473834211,855683115125497215059530637367923911867464212581803782836912781212448049763759047878296110099990183095021,20690533961144451288005237861165807,85080409377227021309897257387905952501,224881454268557395223292714,20852832872608580115221473891724075,3723878398533872686337485450034,1916655063575693999298098441904903649045301,3644650234838854561046080105273,1047162326272099786822111054615344857238719880325340846293236084455825838036883418656173927251,12750427562641786503986608179802052707581348366308836308988546162967419535009645090758985156602779,310731276337016341648780188,4558194811560864670,310731276337077914300853151,268405146651481248755067810,37931064005960353721251,45749042318667342392229,2822581878899608025295053925287,232516745797912476965732032549250519365439012039664091488879391047274579536809,34683914569881133919146,3783299521305122741461758978988,15701080468230212646199895975885553685433953197,295010370147117773816507314,12549970998361618833857574634800724145120955515960511194405555615827025888028009261550585910537139,127827432769424168461616328196564271131025999956542807747918976050739083961362751119338433,2486078609993132530298377612226,270822702007711306288638915,305892768649057673128717253,232516745622669531013175604426462561632954839791531149497342355368780917287894,3464771155711570774510154748484993644287439031524745221407688365091800,3464769509202677175642243671302084779223648001090617018460384336456665,422945496385524513569774732298177434925195573396288973069853043674,3464769506390216752303678166913355101596974433124621301176810358090717,15603934671475784193503423194241305792157520363223481561890314890529724425430851562463,51629088920224311284798076268582198727077746267747864376421345,166171431005100277556888149540350045154,232516745622669531816840785985188533177805754381587690333947050867816836017124,210374345297958748374379493,156867889868458060900203347353665055718,3464769507595739131375580066138326485901973155686977068600740614679527,305893063778948459345587176,1904777175281378343828893237639140104622936337588086912358801903487764438681005033,232516745029465129861925444044823323880884067556559104459924339386950369815530,5298052465590456290417058590304457584920717092980537302241986989927403,5244132572256155010827724560130418323573442804135456157279779769428972,5405892252259058849595726650652536107615265670670699592166401430924269,5459812145593360129185060680826575368962539959515780737128608651422702,5500252065594086088877061203680351317187273361565401721891414845860847,5338492385591182250109059113158233533145450495030158287004793184365552,5405892252259058849595726650875782609829543356086509718207552209988593,5298052465590456290417058590527704087134994778396347428283137768991730,5513732038927661408774394711000614630309814248360861882090815871921139,5351972358924757570006392620478496846267991381825618447204194210425844,232516745029465129861925500927563442636568862461792553473858085332593515113461,290413232182184250965784209172408075299837111801096920570260806852488684841974,3031252380974107750732262181368417752174160147068148451312309065432153563762732023,1904777175281378343828893335730827341631243990816466221260487191765276549871447032,5513732038927661408774394711196621926197668788522690673313088626961401,207399393517500934830187043770225565386727260426428144161382333293738373852713912692255738,28383391727229630110098327749946709306221622689393039398082488027731667963,1904777175281378343828893826144370579496204596091902017172023883165701560523172861,15603934619905051392646297219610042640094012444932748444296440646159408860565363436543]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 197714257479180824323464153487913959062699220707001461593518785542777223422091281057774779791407551561989892699463443871142975997738930398715429092602641672845311096291651902252001847968478341272536748538661856685954435549349756799439398465966047778404245021843874704668310373180879597719726681304013591246429253715597857074648562716424033995941930257999022904466514377180473447131851576556072605395486252800069829687131367823386766473071378146500938376685739582285532941790199897791797111319741897483156753306331107752893570155453860833740276168398340432787102664286700016795095630277376481223974939812308603034403129341150095243144062969420962000700035485849105110356143061890510882877363466913577736779496339163021690042962555496875132956155579054137248959371757304571676200687432979184061421512513131656044553059608357767329135488118514867832561260334923439217575444841243244541762530042293871084844915235676471135941062350051130260811849676246401991698069155428563749306270256072303636278424256999906391311144602864257625894806933547237525737528675815191281695815809429174334310469709313115065554172632970791531756937761444108576306272752740658795575902191119222920559631788016934078245774966086797820571544663452503655846754961628333531731112610929355142834654235182417456549557447253583106807972218872636603497021485260235888081239836427524786391789154202373232408737186877744769190831826610537692952843291130038449226168097840391492144444654598232440825171262437711064275666007537012414365181585069538620784701174956593923443723558751223671608866394842940052836388802173387314802462115605298288373491883696283452510262765952818740826955582678651833391155815649033509991249909914020745215711949480157166461789065014070244148259493407259774256521902732650182041770175687275643038787181523631711344631846413606093310379019595016767272133757429332454309674941355699025276559494491986762523700440768783650004806617112878575001050453201307794990196014646503834604828909610202310345218985117704205318125759719440921797639293527721837479185387791577981593800130708181681358011471269492262421810738212297931348748604502530450993417375761654289565216259327242925936602996487625167533218077242114512890071092535915034746404424463106213158556750212115551837906409481853244355086359871672798624688414831960373957013336761243853340015607053096933509757994625847308913514817136270856395908616706060414134606717969304182436352059639606564010247499737485241433931927338977544545026797400119673444796410688795515538651476452802946200250026658725691420337915242444490248185987008165646349685151089945794467884515004752471190085120377403246491444989333838601320089541806093223684650566353071469449280149938583460124232196437318184127735105662201158799802546214763207521374981905708433757966312978334086400818631299957006999888258822032209098477335427397646449403726145068415387853983914292212474990186828378612965001082368135696566402728926164491464869341932873689765208584672763430160903758247944309162548657067748367917428929906286915778124615623671067018479535459610391609437939001110458859290919142)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [232516745029465129861925521882573918687053574275940910234124515971026942897152,154185807221653764119561143223939273974046284120271685954711345684874601254466061246540802,28383391727229630110098330307931386558478057227116259250608654440693181444,1904777175281378343828893335766749590821285948310357893576234164834772756941974533,3031295803007571744305546020487793088876011838809940511983006059702365077268278278,168165272978969400483782692774018198538,20528215261982803525615111791062027,56377825827973983317004,232516745595640465319985260763516038696982020556701446303248305672016642976781,14273489723036776869669948207053207684411993103,232516745622669531013175604426462561632952845219370726392072864396089450474513,2337458097758224101335254608915,1904777181686724692363432153413373692142734951068298796577704150605693306662726679,85080409585215455757492232271201872922,127827432791667109521123033607166025869773507287556113804361400516866928777397023452081187,2337458099824367543779434048616,2337514919485463383940321651880,61151384419650298246720495578549464244,77655979083599608443632182773789288776857449038439025222232438901432513647570079409812286526500810020,15603934672379084634003886320829063150008667040601355784657607788072180502254094036341,11151396292922269702990285641598685740398456189,3733767407458171298329756577169,10714357139367086731799352856061265296634256329039826845881884674481616465362237274458427842833851,85080409446521439774074362295673826749,422945898585959112397810612339055389269808102699180348857421573579,152372072667166681475007561504027795311918779608527,20528136030194249816311767181176272,28383391807870201452304263926364949265498689350920245842596087609747746259,1904777175281378343828893703565679033214601123878963721650066837321348820364373460,92813249376326536935169246177176677798630910766552,6228591729793982386773252679739924853077557328908930428384,1047162328943588210555699419920149405058682723046914347349891498934542871765493093368421035506,20609434033288573846013036438826485,70273907763060655152212480332921352658597454139805158669291070204590134262384089345025048981102865919]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 77893713791701178297537662105968381425090516254247983504458326865347846034310275100264176463191852782361940744337412421814675126785615841294706312596465078509947119092554106871697276837650777208591482818125169606314489720980656959032459324190242160855632770920361774843377486443503543690139804533948739755650653975151516865384921826059948474853896292058448417458888763976099627892737264064116797314433279057729430690221509054429269532255649404284800785655176291162784679252861570128837116220567595241617047173289000900957126936717718216776566436310356369019868787469694243721258859900263452385792853444671318419450557010339041844069954743592979735165629544668573725899475305226956251569140067561925106265713893251569438377674688301923395869539438104441932551000642942901504073953307701297100074366901718567106987034793471415107850564332424432087231229360237954944032116672716617374055235458041017292428598836924995122026537565961455659844363884973876706806423143151905492889170018748581721484279161217859669874398317340314266138215147211691709974100950038352525278467243672022277229416602243104293412075919600824763055966773711049214316864054771472063618855669804733125666929835816651807377792922086432081352268803484076896929164595813607075286668980104942210083977790231035604098451286405393946434471322287728640355342215969548698847666127889831376559927776243217648875599486696028411755291398717035205717832767471597312972225872131216142162584407128119854829117845191150699418381885771100040642286866724560003059303784910725754768157728470519456021449487871329145498693339115900667097345455228830055826054509190194529549573556430046933300782909941249715694172244849707719337886143017545323222797490247193527624673804548361916011067514600162002673412131812758129933673636657731603208355806645527259330130274326992813828734179231770064644096875053741441380396125023718701833967706010832988753934732179588028476444938103982925944860927732971234725225694425184723809511711438702724181802142990530447691717464833908600494677808939424875040931141210222290552408232912723611371973457676509520234085086887908723376713108821886008221658907026777424825285081709104711776282018421248725308205916327722257939709269230692810746924774572168817011691117254733284968739561132817021427702627385911844661660980743950734050223636291957623739465055190690676676108600428914544827447253237335581020515887050053221484942938610927495008081155940052865575330069082857660755879511519947431442338007279712199346605382638813341658702036342433874542618309622203963119800917521838955397767695411498606054818473975789345213849823498224716747796532676642309384668049729471861281405597193660736359593773546633092410380757863175577442594109583300460744646501119886296130177021007094276366218803835473778879621632538213616430228784449698084371337013167562304114390306502762842950218699030717228656568574041902973732722233962690940137871943670563471783254)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28383391799633839501023990172453815347399439108348087981989594691214945862,25962752096824622490822376517250634,28383391799641875196676104220452332371665766244705305412931296896587050603,28383391806224695987649913066188703614102924397296825543743469658250850258,127827432406262181008558476697880544953937525338543309764732463628947165870970101781639123,127827432732341751441654050417569605306102727621158103919560387781501430381767177905549271,85080409585215458709097398054878621656,21238975277147532247070827328474827471061540009031422962965195812859930238521855016031146559894733238064364117373172816195574,15603934664236348689153921513364348521368850119226415656715479507532268533675566477304,316485394196920577393037467619424441293277375713717347690058831581585532459134188123690554147673562374592883038236671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2297193511474559041229983507062062098009980814561156222910657614606873880124868355019278750711884985684097004559731814338196005767632765764059498897362483093955035293347300174560923931723703026430371797101481073591223206543213238919633615592640785519226549874481773022917955487016715334658343724852575074075842274980282591466544390056562192637378527421328052014450130740013276820081846409692541627537366396421663676923386950373424414786445126607781121887634912370504049084868186718928266732973432031117472062337710527167295024473932839878263123346387420686412171991219620030052410182130430962940753752220063508829636688037126780732243611200092145938869025825456653479556185149054065601812975587843542025846467753553436907224515461764000644585003882490374235870773331977077208862809711284361736053698750390898658386679715831722880671043180830469177153129099960933052522909882138974701732887854833702045972305062000400402704936513497411894439821157113988219644750715398782274123275676904024951441395798884078377309464011219734614623100681317924176626465900349941941215367772100614184281287041139373728850759534039934734701996351985459794964381272941444609432532230699249356294210311469239759133900767925351096241268235460829386055300615657282249972127583222438440661314857712824118518683257933212127432212836699746996687356665505872319628061191093501602102071863349443111165560988739241578831902024599137338516444385715735859495989952413615922121149852265047297111311905381471767546898527508090217010554830508294543003959336836306603220764775357179094129094407983367356856537365741287259470583245670060254005296236681288604924659390403907213644442263729003922880757000226514917290063872260432396841948236815437634794464176135488530129311397537863113054093623707515001885062909092474447479244379073329089217528638761793597375596361622935458932860085106195919778246857582506532140771590912785131535024321853326775841471315856988043499359186072358886305239962239732124095065252211433617349758635352412094993402100540518815169275670993182869439120061784926174347899993610246299665313038992403323023569888364770775783366107142369987909848066681277744612164265677247992721823332314584290278156639150300320932739851233390207586963660054024592228875482954602824742514826603248015301082773964293454987067983803645245788739812793987326135804497027350135839906002403828882150488606419042809140212351552317079108306170803849538416663920507961616964339747404264169405916880528048937808178979635294163389521120356000950185140096798416577296109944631571294414029801427995673110874880203203011404144205143790144579790913246509745148915777511480759153375955942161776659123180109710759645052295636759754711536130286288829217740515729288449394720241684834679610456481045969916285885828241639734532174951547640485017052815674350843107950444014994941)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [422945496434477560237407537884322037459490087476466758625549791439,32765309057824266596561,1904777179809490145702855804415823147811818409723130123143906297238338440524640466,3723877189608089100496201887955,232516745433880786924068559995185627979410705739530128726465502908649395106006,2466271568626570575576516309212,127827432761984526065483710189823050962041233147726998074247605405403712098103594796888308,33059159596418252845313,2466234086612419232978899841282,3783414369405650210784450162957,85080896343200215667049097790971883794,628656668678496893388753838286666133186417732156157940275965079892,1904777181024359288746070999119937904532040289743979997014767537625418943983169881,1257883702847407272653900198234,1012785343272963169346922646101849777090908,232516745676592715958678362549919152583762443261713642863070561617380012634512,85080896283817785163665322033730826645,1904777181576606856022039245390833941461480400096625235955518911515669074520486295,1285031179854723541911209658019409779929498,8578353798703870999019765825404671479607071833671905433192365977327226294090895618612173634187676,316485394453848430220811284717158099498167037671095125082847835161630623454906208273147002894217400731330351392010656,1399409925262638335228344594871771388064162,18700092864854218860470127367106016346221551124094162215898986453642347058105590657445,1904777180582647529133493145996964345534739570660207600767019367620057209267728839,18821509670612031752876116116228119426458013094898637419221604421448156533694900646348,38633489357375480425090458993195970555334381066712740707214059954215775807383826304561524491617426370560867086805,15603934663328189163054806417470257382946957880672537967517904970637527628460239794651,1904777175281378343833112774207197691749537327349597008733500984229768076595212770,92816505546477671354031900157256269604977074123236,204720584563778265943982964540932272613,2592648351215527866171023122576068020489180929818803517430941320466934463848874779634451488420161416487893017906312557045,34130252604543173269105604370306036054165222914388343881268706900616932103193249444944580024992804096170777413466984396272127]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 13268977414658952098746413028965024357731716077880557788986480915213082299959492236611071964399956594769663014634971448638667145886521616991262754834267996042300250620244917455993434771441701678746661343907481119901572773603287742291675183256965970108963630777805839816666158955482898715294059180900257939077818910880273136885378811339209838474239648373850461061755748878981095025722493163394918734223503143026392150073864237614123710212927756462516076135784086079783766642801815455921752860908188855336810948445068825325981586003280030802915008867746204665240406464344793189176917754875033266687133607331096747443477013996495142451585314485165880611426143382989045361139758488397055879428254707179632018928967714173408650503207528759282027881965699259917541833331192202685039313993657357844516668743507794577243783177239116968406378341682768066438495156400472652442961157101505562836323301882679990113662896632375670804702561956326826236913228495852388818833631863183473672798081270689318164324186444406282517165124261066613087452197315633210416865357698503886273668030370664213940774767754655620183330700416275492479521193583726797129482154811475720624029610610401548789914100495892702310532353577738011559751199119244216134494192506056996431133067532044468773117179001715474526061057381899513175118145259045275244345431792911821528533108634562935371994349850147922893440484237570183459489375188626386259352839271774207729921962305958493396770240438638928579659909825026915463779018741326956674246323766914082814120578316826235750043516689674438963604375017358016100986695554691766628331926978934861195837818458745210719424339189174385316601038198668867239458057383688039079144188512618603815755500451076905899602811370208004614554022843192627211396497993758977246723241219130201550406604585369312700019676407896262308391430654891246468363430069149801919873849638304544727921480460095124688034446338229570193217436431668730277105311821397486182402768961559225210828628363741402435450416413818992731173522977884252143755136070847286440313776669141331948708971465317252646795284092432676014742518090125073981515536621195423213158698847719703045892926751639155864012603615584760515955198121714117943101561775336811425374637557419729928205275569273717713056129988324446523350218039067432014226063550245938487515022319447823015729033940203518723658126915404304729682771065385253890723787124286840226260911261900069087124916323643129236316625235853217694853212404935034082438128865655540445482304721927519738853411371958012707319896764254002235630355150801908940780563315470487036845628002024185837320361226796923629155287200017402410158264951839422075498476443242084226381423102527988154189242613239443026664662134865834280718467957678250499718989362727552576838306909993180105066052822849490400848898345921201923272328979533099265267490146965832824573637686546123553476452130770998921568)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080896194647411690709293932947190360,11330128952835664666004129880562502312966140509,15603934619905714054698197420234035589043030410434032528404228721224788235773587403363,3464769507595788084429921028587488234143740300991954688714321890816798,3464769509202824340103824033435876000569458393938579892553860024021807,70273874371968921038269538805960293376013557091682040931110353092630527225400385048105213187165434782,696975387951878081210207694404365866120096,499305255254859253689562037,3464769507595788084429921207004343511807414274923340458618752169063369,15603942085787335090453600327221272156883095660937333781241356188657460243061229237206,1047162329732878965653224925574531074010937742597361160999093585161645759880990208526421636071,85077488393292758310187503205988742120,104451569342756388783340535443461570325477099366434771746569803116693888636998198211121513432487998443,575683852395045857404829295956560970662626899309619109447589165017295266937525913478406128586261902832639]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 19576589272270086727302164310702272324988083169821420082610734387398286451172382294667690604486159284947729989103503590667921424276366211221405187284285210088188840132193237853921408559983565836947190842093853639273519974817338286788355870821351160759023341729259498182301086752740762491759532256016222709420102354042493543723315610589555045841206087824579241288619380757122233859962720119088444949769489458958233921366169181569755183265191383697874788710937664068782068544859503021049403227147934908067969969384958534663167530923028369656528484752654478794600016829190345783500450404426778173598814352188320279485357615532776616631768303378093258469639303414198016882147730690332010283125991654409696625055385473241479620111039205865608143676247026753264043333008117743445823623414000369028670017339332683636518273417122733337736908728098931626406308151168868263530253569173382031669188573853626289331719459784972313763892099392562408748076115930189664423200119008825898770442117453415219632268641096349009160115594261699341614843312530258202863264612941742842531766846989086977497016277326503191526552143874729263250796973167313233576757247319232455596810796920553669150063633495259722003710205197171137998981408163442323822657359332727354494438852014486154275170070453050509776620084752446284664285276318226133248086624690694990898423659770570444031787111221374294420946994864543527004954626060672806402395683759745089644904208472199818517094793313543446542476783981977274295140907225512246223048067087210771383862294130385817921728818013589477847915701001185198397356046624911337171821692251267462375316895224135782877524692163591007347271024973472066665680466000255382464376637934291588611978712561310806849400064958084054998230427240158879991543020277859470177408282266394762759239156017066254216792686812566379223586669972518781577120963095744166345728941860762208190749654798988587254498199833492231405202906848031414259060633774399702035488132606421480278687185376311860272548688515161120143982190338538041405378666706689229600767864233772353467705258654885566439703592131272620288954933759578245603256843279196945293404977178096428873369258300627770980139243605422786987657941384780615488963000109672884609890348694850984143628450750297758661745265427008134460552283489404277710890088467106924315813594589317069509037926814328176230004964166848573821066758462582733829200551904292439566223616249192996608097226406595473781650129461117262182807882529528045382725393523458503411828060167773068709160531481036993086560255887760004820498341340923313918516336747432642658376187947774031575544315247224795433008716697118210510945015202744974204446252339960745799287478528877879161736401291216840553184136203156708339794527108088322023447801123601171922679169917232744141)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [643803781651498107510304060535,117291216078104662915382775863175424173197870380237,31732093114755835901232,51629088920224311552417912339394779895615782098769675037881683,1904777175281378343828892845257418072270583787701306946907609541548198440695117141,1904777175281378343832510172512434107156956056426346682943503881717719002851259738,1822439979614915722181572048239,4040782583748739252703300105633,19489302102314626121004681146526986721057195945123448073271081374395705846422279763369,10385792160306032874743317551560107,213351479115639299944514897552012359094,8578361955305428548631646465569601107768195695342226818417112899802361569177670995707263189956046,653316938345307320557420974179504009554198166726760064356786058704,162184315222353895374032518914072786385,422945496728848404380702998343792755085995525600221912353414755796,2047364697973504235706489508288067883644375,3464769506791240155505179367704574043449255826429935003135219787019766,22067737062483081221959263700825592,232516745622654715646347235125112416728236904932221430494923393946048269170175]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 15757668265254589629210659682396292623061635835525750743074563370574368911614724077039314198444337286020480697762416235248920433053331125738297436566982855824136712185658202233134218514977277452378193524506031297223543258184781276627880547167824496208987902329370560490658267807331104344478114099226369909245047432950985113463436063777632838896800415212696630262985237567358305247556766164568007320475055231799019106273998984784684383780173875966884582196930324469195287561119182496011264424242205877494552496975564179575407939915726451857926117538582104659997804696658523521557622480242903442620760434270924315945834478666045754685850527754452517457544938215225954106568228359024055590648123017372925120742647825505867244174679365811083489689236806260140530052250469661699456549110978017987840137151740711568088895604436152090579198190630360114769469150004475519709106871578017961186965827632149734477221279970952711169850712807581034537663133892619133832164255915242991329358485090106755493737917919480045358730068234252251813367157010789615590334863728325029402625610193564114720333585069534681799581919043185730216434802894322067295113777364402732881021130791253197023917849421913329331315335234192228306366445082756985041177804948683477740995668396556048380752025954621885563640995290560317637094142879032988546183018232470142477168387500975210596404568624690019439087190636105601639411662428364678411223366267760374056985653497273553932422126813870617544442026042646856135325780516073527100735634607403184094518835333579534615690748926343426243472380006475832684308243184620972292844626403721992783419505844909635577007250010915328390743442350336954898607215983456975922255016647552559807875573731528879777284611365652400012176739121609189265060449933698780169876084168537847044991834564813855237634461865276482788084366040682998388576396477327024005116891527567358326624860287494771218231728489161843533357356094684491284375863692548361621678535919495094127974567162879673981261663465522784350195280800350685508990429899480674420104273805638733363606888812071509929187767970100098473446769940607126292195342890669783058820765715468721596193062126413918139184664385836442567668481236500202376880349605940380024089866484607756598191153352061698389456041322302280334150857086484203784419347643979109583203547402115781033495992501070921116625850144727527684926721607322229089513687310319464914326275861857852156854771096457521299250109624171363972959020117255229441575368520776863057894795306650630775783406056730331783744553371190713887619703668110320681609343542208659905946693114448135531037718628647312109816625039037299499667318703163621601383077780957021522817238176294701904775203308535008715368696844103771832152702081429932660033527573652313186585259927852682410784486385905684458245154460991420054943479596)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3070215825937757376390993786393,127827432406262181008558453659611931311564843090289020129584214818248184963417162328979009,6302379018582069248632577669385710673497429545329676433099,15603934619905051392646293402813419470467914072307782214336293921886405837326074918605,3070273862641240223613258512078,127827554275169116698667704414631979189079228247673598411250875336848435212546089568614101,31436620943808122173144,422945495355570764990973645267521605276292459680625925780082177757,3464769509201647221893664870236833523456254363968890970048646918092519,3464769505586845884729009450322309763559675000565828649584895328171752,631603954388920033909855359428586725717740,28558900509164714169720502517020398,374784271350003903954630392,1822452069758609631605758146297,232516745622661302084318209667442953968950400415209255659119883279442300024570,261155133400569264143513339,33059303885337755956990,28383405307591999215193917769986117120666744596642424870481341138217121549,28383391821034237910790100259602623389214713053214860329528896496167991056,85080896343200216404954926918962820882,696982702843496172789538371354312741369622,1254941988854449691322371102518773273383927255767846934124055635357663105281969587110776289047,2139382854588404916952391399192,3464769507594709177634674594694871430466054654129834522699542041638681,30992789678531565876379096182634266,270826833519922070271473435,3464769497952835706802402481742676942794235311232577457166585697318684,307094610071945784262997789,232516745690072690297129473370582459017360489345115513798717101122860138542878,162183666145628870042725544627421132584,374784418815867903013009193,20609344882262342339394971699525418,1904778991269011922619129103369250681227418381221535800946680840770892333543503661,6302379007255431559318080053307153219946236142996199225134,6302379020408946295296206317140316714392783319899592111919,6302379016024441383303497562529262216243934260931794482992,6302379018216693839299851939834789465318358790415693297457,37340155633507915413298,36750166096499361036083,28383391799641272202506836633429377054084363450557622544954423457906341684,308307963849053923833493301,224878945511374372552292150,305891440447448977056446263,301054999191141123334387512,454574852247034997724985145,459410260233429169751373626,425564321925098646422992699,1257880076069948437562737538876,1267796893239991584389442713406,3050387023611366495348329330495,3169280050826692272139925960512,3169263123504034425896656484161,232516745797925641604252837572123283869809619152419989331561804503239717992258,10304672454427731124352693495117636,232516745029465129861925515886763986754907787608874757955569303652305538791237,1904777181576499016242803491440064718713333877074330305496192001742626392816662342,1904777181576202390999840971338520775679833604223017795074239152545853934939322183,26043881727983312981501561618970440,9817854980839891648580413259822922,85080895838114635157125884663571363659,204720584563778265943892888149533046604,170826000412222565736656376387026040653,84415389889574636852173257515528238926,249922448483093774197918239283424671567,691528878591938620259518656872487829780304,28383391781533289223365163647817278796394981750551447527173602976342128465,18821509670612031752876116116203524655034946792025352208244022105224787795175155054418,1556448677080296204099927756323492762155926314246684119749578389034108829957232066743040194387,3464769509403593500969324703274512885004835883708277210052748515391317,232516745595683252857849556794532744580679281989702324594332780022959189178199,1904777175281445746991392833223055362837128600144979411941521377935269376392345433,10385792179651207171816620146734939,10385792168765562006875540051244893,9456463395362357816086209930516233741516322654,2466237717670549623838492702560,232516745595660213383590929718174984372279556733234298106985874149859904108387,307089591692840209402738532,307103758792315214134687593,1254941988854872153333524753541795925525706208966682069746729759578893099385230925764957747052,290164629966060217620412269,28383391819379894041752902251470904637512941554364532828200706164782806896,2377054044537694143150382397297,15603934619905051392646295612770117011123786293976243694291200190313178839508702148466,232516745595660213383590947679665713106881928598082551367685019321890088335220,3496097431305362715747455645557,3733781917667456045622030251894,102809362418578381486961251408287532196830465386340839601651691038335527651156411814157856016299079543,295011108070930515604158328,51629088959148484837857811346778744727448380503261450607703943,51629088788523283489179756148060850279042439063464722331252628,3070293205454354057680053286806,13827975677488480136914958994557705413433309082,1742414545681901538749727309797123169990556,38633470980261393357048598312383448747144287586182986011754298198061368145935474283404735249906692283263141820361,15603934652475662486287834590690411864070995299958129677979839495950870641817397671935]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 53985466038861633273812283047023437850852875112377085664522820515524473989911339113098359556457645734924872560737510207096266146343864353386098648831951454319129853939965802600419412252418881314254381052549000920751663090805692457962119974569383935782074640588462072265467626865617835333281361614576975212444146717077739391255514367133440901610190469099380683572054535566854308677024468195082718981214392001005814276935325620816111286211149839910754755671748769175056837451385305025877567847849569706858929250528772436199819914724054194343498728815828170506117304563342036321837679766785213766399376088476902053305428540598258342288844629272069057668025184676405290229519355133472409294396602913552338749086243403512762814941463147094984831974936413295386014755462696685556318398727805486009064449816316010569863016533300310057582636072740502636616435956542982543062772010190815409379609063909540207325886496465728757379805653326696416933456176470146388881079624561793460572390169626500578817521331151447517617255220665997250486849728751575436756204888503986550618573304068443900258930660321949048865780989642097004178022236999582132894952205019168823926522664917261020693350661907726123402650565692787171505896792779727097458864880595436173453874978959958140284861568037847726829972381369332259892002671876583347194085749464706408736115965891219767282167691475281038002080162687605784955570948339826418186459664834352289018343955716614598478177176826928019100744030307202747215273448813304543898366819345162466578913533044373742986323549926951874925968792643739566946058632504932720743406533266691125745384642189735181209903038439373963012732624049734457414104793118320678826217719502332043796066339806669523537209578417438983674654064059384453803206035922823900947511566695194697346174585108121002808898487644617361450154105986044813669239519921459470831576220815550723138367211488932551909429188737881435456409582650542255022291315969895274649269144618897217105441341976680000155782376215829332020611175509256364839854744186271046989127308725615681000195416954327457539950772597824518380989538687494105153822406635152814430432556489504539293896477959608199097687642219117290913969034185340023070040036592259565303455997062370194611104724109141146018139909679750222627657499707926519433640530425919759067683404973302815867619582850717350028698679683849305610311368734446907179528519602295419850345569308644450897239484421154908212320904175399771333500257359366688983809197836082640892582036626693087071557211920324828708968416042081781494663510086475230600554714097536123759587327120049034016246157894451019898146271961175609702959419980352278935552131739460106312015049279920608677735936820125742179507163813211759583042903965409369630362541313587240727153193009852553816287190877915708247499737205267715629039649051805698129536330201141644548461724092351618417707753612272748304862937058211817228121155095427880936946004133349416155976016623012449669341359438932427652598186368360329057849734205133528829314480295812061785541629156802425602140572109436840696494113896497682150237599271047433284230567837996483087357365401488439535316074604194487400195299075553671544402471854411664926187641431865167617350135749318997093735147803577315273990229978977698161158926844111618781)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [22717259503954093552173531802122265,1904777175281378343828893875262045541884353770833720821097636485129471568233314386,28383405307592000392180425439539822860737047345345357775634922150258718803,85080896313489654871773947971519690963,1254941988854449691322371102518769255425764508572285160841758905873474749141147722863192717524,10385851604394557576544077440923861,165508683365263817866239724020065548543,6302379002505105212194985781412130958376168858310662863202,3723878398533872721526152509796,127827432828729624996751871353511700535260420157394068607740780309044086208797433335298407,3464771155711717947967643242205786641232535840528076316867828732836200,299838987155334721877457257,34978215690567396079985,147561671156641343425593460808686713204,33797804220431612361077,232516745730501088752503930058995492547554788104375056793401424259092661057910,1904777181687102192505262236865244619142922168639359742610187283019525295050766715,299841053190673176907659644,224882634860178119077837181,127827432828729625659400405428750630865516091631301489604104505605504474180114586595670398,24340010752750362258767647353649536,28383391821034237910790100259602623383897557483089546732207736904171305350,28383391821034237003522807782222376503438871433941905246794316708433541514,299849023030805142542399883,280497946802668891463137676,28383391821034237959940720392434752670274598863248001464570731547992177040,183777976041308259002792337,307089591692866605199047058,127827432406262181008558442138066432677012691130519480603731959950471776308969850116651411,232516745460840732386015666595975757850530346582938433667090415994751423527316,29856974723800339592255804840262038,3783299521305122776650426038681,307103758792297621411772829,1904777181024264938810182714206636478391168651840155410415140668054618152744434078,127827493566755377479390759616436021276617619391450409840553316822641843350555515327265183,3464769497952835706801306087851289874571908813013338971733956592417184,2139382855178916906694038698403,1047163324621859295473054996868739020181841362725903880415476325259062462004243956363577702822,232516745784439085448979210721126241658780698671503785538887659664488153397676,28383391819379894139838605369846624255464103304169710136526263955978369459,232516745784393004089907812504869351973560398308049748374972648302789962676663,18823957992635425298685299568196029,232516745676587773017008998660030507825134335683902483740108966400770433792450,14052044662656091085446074531999123526212633923754348012600161313500770877101804940761552981801418,232516745797930577515837983027144108121042290628622370922409170283362467625419,14273859983483984968069845238240573486512650700,308309291564150719951124941,28383418787558704686029680784096687298349691297603507120404495467260328398,20609037833230077551599867666577871,1904777175281378343828892845257418072270583787701306946907609541548205037764884950,232516745568741408548634726111719426653019844121496841302086915787856070752743,1904777180692482290969787362900105129315803069946185487330722036759079145178053098,305893801810840989211933163,2118529517368282776008946320195596223534577598440426450128898357565437772157839746225473986088195752201462101278849793913559874189823]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3517545759819775658088198760439261472238712503282791785002904630120597502130836220081130353787468619502346960417748444037562877085344839430514125208058878347070857530028869834090057336838727708846710460233842318287015574833235792078739057288043678607413428489002604658632324636968732151581945955414445523211378853133597746772009313694019796395098542038265711741439029823115824996715959742050712614665382436491490461610455953811668597806334050205149581088552422580644724874034934698898281880511658534660133419216532592779850951808117933921949406073365606386183154615779490289335109732387501766643815376342980845610915433837262384082152513274702035000196218345719546104557260526179576622325103795434625897999698913639890876194646809988750886138348930748172726017375009831821906325752775803719468664979434712037139833373259765806689712250808420826308995743360492171964929664352517723616617458671080738172037080217064369049130307894408539416349193404185584285016907381944358428068233040311482204145388173162438120907920005207228086420923242149194600527711185329275417412207706659627422357449785018868797372622804867577480408434562724517239493711725559190564080012676110875334275944123565773083255164013055799205148059428541788370406074163636692149643349913996345350537711537514033699789829238175083592735467689377361889577775313562837132859362719489589835110959713024947359140423682798338331080731542317637509229055035658647899385510221247661808913624575493066512596398822809414506222399454759987567399121541162150658466918675524853740675617799772209321528266084426060256331688596378425970811978587012841212776116738092014599380729286322121659704779735511054624966320975607081964416309188309103809829839991022792122795206131264020601151788873416085977399962891946405990631974266176604738212378885806627940312564754409365086800460114783230247896536079534138869864998507135659655817057472753749093070903843383676625429541960332407931312553169631847014795126464731670762895734679508981140695862002554351184422366715913655478006326555418967392488914188872744866856914974509866725894030453532217469558990223879084808866747217120497850608415623601873252282628539719977249180913910254876126517723715356242045650491600410219359864980699074308078013912373693148373280453405343158287317899854781270023509868343684607065741519726018454047930783621764062833619646967869232700622853484287494876920826439852750034535345334384264227163846871050547752899684486312995352506755684096645728858238589925048447577426020704650975159738371170666754362917704197029937784931140038028769564892264488429023046365822815878992906935182728019470472341958872874778540808174916043817079266381580737485661952566669924264081376140653115456037782981472172817776728042095248340194546803896504844070861603963348401395791385531659556503161873457821846354264350757849054145481155711042197076389950935254311443963595914842763151454429669072269474243802061786203361940810276445324145397112472691296822937125176953877731823942984061988431912082222713657226705750679408035290304)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [232516745029465129861999165479444918184966540674389279642579276465302909237816,127827432406262181008558478345394559572953801002005352512243033286780555495554791543880263,232516745730501088551538564879721517175137628163319707837330350674477732248157,28383391806215857583183253914811008692426570228364260703013260237703396042,289508606498598069309331141349688645749871117272037444998776106692993895807706,127827432821317121040061647463993156170829942302650703594501421581257599058685291366628060,4715999877706539203660230086366749174202772699223840198532164369317696674707219404410413493434237807672343270,310731423983088098818964202,7601872373665702791757515075136544766899942368525487258358,232516745676520306325822551548240533387687301477934125639663269604563239222118,1047162827299037932480505638940788004862041460526776383084294796886942367998388234452298808202,1047163324622215013294872684729662754396442954047158699187423091049144703932844627553915157503]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 46430772169086201175037947500403152739614124100961105049662492402466534593594446377777564439160358840209065026543890739224188093712647682660633237846114585866331013430880524626241032053942696646703625795467951806670292305297958075290837999166591520021227472404077086869295599544401902208504508593383770204548596717604300395827628996479448602847055443423800521712410857264109459003073095198308452047212304543351893526830269090184346516253008606927117323047186275475735825453563040791946025002029076285991502212477889191991547642732759736807040433722205179751050482840748310028228723904295955231553621654092908977039398786947910654157510025116828239425535412180785835131363707495828598206358473075710076127812427171781865529322941224527467806534587603300296876894035214874487257564000951298000968551200021980421457764891339379525184702501630620340092897029712999818111110999810263020849378679728102058245047600908432511820908888846864508810246842541140111937104998673822600594119263182423883911858347635592602710255922207238589864838173957127235635603361358986166420718024311193425104502290902707827660159566867234229036734586940025485250501867460032146319702491869350551150685325502835060284401656103239878316947381304437599098517117104063131538669883588266395692549688860564022526790661393790491535347586048011325737885664238917966001425745896234349884363507636700260366767080044765091502491615502049289885397623131903714762351979389785105432110411468489647507242620746108671113069081348103471238189585623687110276657071646030407504173300912768260409217193585994049997477974560879826396458500807657750165979007087782459174286790078706674380236886659406510865746597482864284681553322255541497691425647645880162943947578081643749387794561289599578923051322029042053819571820789453721405495758125712531370202861815883605226803866674558599559600223383377218944328208867617700585678590696784170039590204754352949708255523577798134563589924969205027145017750348094888969758440323408676087604134752936125140033485413667693458107612575284961275379523902941612774957775254857609371498325516628453545371695969920900453142010460903663980225034409421877653631796118919719172539628268494357100221186902394670535224931671937108769504654824532859146506234179767939200977963574685112619352910068296198218889894285050880294571583873637865904431737484890904260045012804458406445868167937456292649681036984079665281675934373929308684634789246962984088334483867609158513048340984551686152398757560068658554898793030327676946499382844544070541207381890351106564039990493957645910116276883449212943408638473122368900429215198214449300522071069786318356523131650836842580070055866943707129231023429255069308126736339346743112879043642907600385012633757118166996371478452078995351070081740665043478366526653748)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [232516745797930578118832131342643390680683613654298896825984320168034655190028,232516856279701507306936919799782732266538527290751704452986941906500910496820,1904778086643314747858427246999822335336751535096867517755768657926087294797659318,422945495355570764990706036325139318928232445668035852228010884291,104451502593161515040658294209270077046057224739508713500425374026001098271045831395433880392707554524,301058836564314606005337309,276876482852898320895098078,1904778086644015792047854111308445373627897383735388726969990480134234522879180072,2416744297862550051749986876713,1904777181576606862611490519518328593061949441595556047994232941277585350081822008,51629088788521821898225098277052504002584149974429274609728844,636161881881492795024783726403890509783828080087508933588999711221119052917472364331491948649131681201488,264782354049636485317147985,148887491024146616430709257248028147033,3464769497952835706806056681850854330233835683909521931441024262913371,425574947808184233476799836,23319422840687685451102,29856974723799454148540266781785440,1307904924239146329565350690437166173562212988780261803304696089121013179578319716043223940454,256315592190391944733572455,3179143669062061910571241389417,299846662568260596524957035,19797890041791246993900453969018220,1219710258334838891068355997659837873012079,1350399957476480992978432993286742789242232,15603934619905051392646290992136603930486200791233505230021523905131844395085498301819,28558900509164714061609924083760509,1306833172329578578503313456417946066533759,12489767652637558974712435802276497049063636353,153191160748884855064890330196474225085005386147738414092755688634131785240646099823148426,34481304692310592136937383686126988,102316889934804753778276327811205780566980180458894,1904777181466124981416019464942635426112890241187472095403892261959193542550896027,1904777181466124981416019464942635423615206777622652038584207382551396655903325615,3208151879127960996437893534920916341928310494180911303736046089725339540405558942531471300012832912447690354779688849431133891134051503771417362749054576249893748991999467,3238278547595152103795458567993146659013402986634318282271223034506875712503945006210339078099030774729506473566955421183]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1849688762012427107893150301917028375055748743978687525994548680869846952196142328165402644506401147086107373584291515147641292098079060729112975991603526843631057253493493040244625023288848543947876029448058415938777096060825214726057326655653279600540738307828703875259963871666059689042758296526357307751115335358664369799237668350867745301430499351520725868538184041947253078774344228600436579845232957718115734754733216328562501478811297554074843795540996367892306203110315635247426559846384583728082003894361343532400092713123513484681991234130075847787844643497820795478094925426641997423354429517766314953217525348494439530095536343057136151773895863987997302503446225194380554699583918518174462395599395048976505753988850277037801072432430579067291476995160916883732465764746485345623857878129283684548079840111340214233629711206839108782888599568113455650722910122782268882745383435199979031973272551993791257560654666668329452821918072010483529871020301373316516254602430031545884480633001126367008569159255898343299869367273400437058312855336194822747277183907957952742662316516874136727556087562206858202396545496721993213398085542304897955049849557725834439060157870628675356715686478790151003568295679492744242189641702753119766832374295168021522805145131939583411989008263508720638182982236971549922182596162736131594843732645130259011446543830317003378230435157954249427302613979549877479268220026169766480465598667999853390454964411887467496409276430108922078343260418100419948186880072559619963547144288828335051256519309908123624424828155923474812959548419131566823884514210195164605248783275646601187809286932501191076816348108210362832341534585018550899827670759466986238548507915547314209375217862151880729293875321878925117900482357844898355077860518723428671373721331717706574935499467019922713517159248529487006662150956798860717887124968482015137259752415239660348909801742033738361462996199622062449182902768715250310503492330076211683875300412124136338526236130165374506002313992816914389548699751740491313354368700278205551338006576461383176126432539878350203268714633189046268021488469383889692047167554674057878679925284674297854029116654055393513566357484807671211708368370769541063790003587458685828329757095341629898180071921383009017894832680802935676461430351198248407737168379432196579011185235718795667336117613133392783312319996678418088452170024783431765011440592139289688055234647744009606400517445657179366461615151325045093811630379073675900759845213710382806537978875722964541135996778433583454414002719399914689220146996379844570419767423459103406932304129223631250019146815083229801627202990586099958433533235206635301600923262404121112529151419243829400868882781482469315730937360092829379147157499852431362241431585060782995937211121173142697179793584849643667688165380610172397694093909809151645500699781677463850954731016694411276353835914304937908527050857083061388)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3464769509202824304185959526771758512246179161335022728928525701529304,2971186667128732985183248465626,3080108465919231488579311451867,631607277945756658586032111525663819480798,15603942085787335724091333634812188300800306940839833400509405924021696260306201657055,305890997725597805096976136,3464769497952835706799112541815927817411184271395480839588275195952909,20284727257128865654763462301925306,104452971084248710666339940786361407347586200297124378346799918208520062358124174015425011453719101379,15603934619905051392646298626293925369875017215854828673556238411428376492279360339922,308310915688428879440494547,6302379002505105212194320923124094445096419818525464379348,2416735833167969238118171852757,6302379002505105212194320923124094445096419818525464379350,51629088788521821898301321522943062040173115214414524575563736,51629088788521821898301321523916479043401071936955643408400345,290413232182184250965784209169849555508154570238641620774136206134945984200697,332930639949011291472876731124157495683318963566907623346176073763023546662911]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 8965747105368842070001644796538130547029788586649721087148986743415516301030901366969524853511513545999585169195635806296296771493058313402068204134268470876852461173050365049375063022721662344756924348195620342561660307011285440793452420749157150372357919737567816800189747443631431780056057057087432609759468987820406450483629524089342288555911290901225500079319599327908301132188163627135548536011881190313345420570670096234273835761633241593231423238956668818923534660068457862563199439549038267030512661168064996705158404687103849609338800090889583076114016504954530301170743705206409073866296862075269682069795573038180238777797034409923038555170105538745735466384781483019884902278074877779578812151069458071912033801922349987705645501499742777113625348324476196342101734191820209673109451415927510229444814455234437949996814890326949173356625629303219582838611363284802258586105255181629249811118639405567165528707729986006618149795985447539943101202021967753536894012700951960693310466801999817757162818816616377982164919821796472687096683435203292855679743331247403254939136520388004818947190380995332268478593127895375044142902775086117141050093428186978946261016431144022631238486712813699308781369688300311648108989780653794142768313150565281406742230592920085992294260796186755696861164053049712965513240331532403277784247035253193820708991833418485336996764417939533849280668914960684085376223154863580980308861458561650658446438426030981250557769409833289954938285419395074167109195052968428171156907665780932896174086136726150193925745461235503776105745736818159756810241475967370394864216532138486353916106056716117663169643165065391986693474623272526266084893425377748792504867909874707264286168381160182545207300325120750475469848744489855023974926917094413488395413630312897846171545771340513541760235371951762901658104051225521886489872861478343361308075375720484917665118665039005942345466482346213653021426395131557968356827560666740071516123360273702856685364415261483844960260362620007617059457533836091807516710452562326923392303919631532866182681337337838233997591281657613537195125149210844083166520946636600578936748840798524627018758617839852228652680116590775475895799750992233580777249615652803060983633451667015809014846781454115084880948341220978249653465591660759192244688639898189950124715537634386234232865175435531907397345836249791629766336028811171782708195322380453829093029651011496618234203491364929648323375707375843839616129950182322539620010381557358736869202131104144537174668306336541123110068735184071768206336295859692021331966893499642116336754155472600698288519290748557944709912875544094584115914494807492992216762001050623235320489128080931006641032875991620113139836252933343061179559880650389404504876093554414749979626942844082821798956400274211351749429053781)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [422945496140238414198815087399374699516540618340010387158372106325,232516745528276803569141881940601612257493596115734188335543789717689501401175,6302379016024441383303496182424180356407093383630664155224,25962682755250377431154673724080240,51629088788521821898279545449846108267606499715336406400155815,51629088788521821898279545449846108267606499715336406400155891,6302379002505105212185680941151492491922545072633642139892,769333374329236476096640590367601455033243747632791836,3050387023758976494331505852702,3050406367900273920504092868896,6302379018582069248632576289280628813660588668028546105742,51629088788521821898208736141469042025598184251531770886799760,47375814720003722133922,30107896884559181431203,28383391727230835362743235127030164327064394745794853028897889036897534372,232141652194122239212700069,422945496262838057468086266876025179997647233394761145862448923046,422945495355570764991062935369241966020260860778217559604583121319,6302379007255431559318078673202071360109395265695068897704,51629088788524379838426099998594328121330276033095515633533353,6302379020408946295296204937035234854555942442598461784490,422945495355570764990126140716756499875181540016622459181547307435,6302379018216693839299850559729707605481517913114562970028,422945495355570764990706068992244920745556646018364247698633048493,232516745029465129861925444047746594802604533396983265668799060484346244907438,5500252065594086088877061203658570587248302115990742807232864347668911,5351972358924757570006392620679962618543297821666769658586794491298224,5244132572256155010827724560331884095848749243976607368662380050301361,646734920116022496388801097449274607534267223264225744902586253746,659898956574592144726040850909733411574129110189294383809375125939,666480974803876968894660727639962813594060053651828703262769562036,673062993033161793063280604370192215613990997114363022716163998133,653316938345307320557420974179504009554198166726760064355980689846,166172485670591416561054809473175437751,370025925411878387540559348311574432638447283577654840248084602713885933093304,232516745029465129861925456021829509476470213722713161774961815401034735043001,673062993033161793063280604394118887475301365786461263832164155834,232516745029465129861925456021829509416575864603234013043997553079533749846459,232516745029465129861925456026214549660801507362104235055692647074557221323196,370031225953072722693548098204076304794435038917229066404175544397261361988029,3464769497953031887189932973197649876194916051437689951553261117817278,45058064921346753240080885381218542029409056474085979278205210120061632959,232516745029465129861925521882573918687054903666225686169145078751156197310912,1904777175281378343828893507418227174209446569088896935338281273231589213807231425,77656479721861913455173794727037415745096201182557242869750941311171759389339888224059075762833473986,28383391727229630110098330307931386558478219516106068143814027828494516675,20284727257128865654763457466515908,6302379022966574160625285044030341059132895526546526093765,28383405307580750403678823217702085367830843895181054552289715495810023935]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 171988181283232287091930428056843575168385295679905738489096988953012094327593573505686208488601958230909944021968734448978746598994119085069377176993052483775997037563490279646332891776786828753433830518479099635315468316585208046446129190902567093140386455464187652030048096474395407705842472228498647355412733961275283692153289150082512321085250228000323027205080354727511751098548057203270794647619298661039292047111823839872591920670479696332360014711478418414577740683387483392396738793519961738552293030256132743912483251229219115723850940977061345938348155630073346773023257302386402393905256431307477304946193573077352587647855663252685267540424971167878420849103014499509183460939229089016017306052745771103303959050872479430157984781022343471449834110375874515482414836948325240985923802801510042784270536246631901823505444104569918487259852635158633683131541381218242230634406024827456511591492840214685112832675541437611458121419655731007604075979543366019401571883808854331508488546093914410848310280008535424275872640053799117082598897711142916394935702405124908980643899324106661756697707181924935754194057155754968507791279505896698709610299380883820969237216806721124220814264713000320269444670904907067220400452293772817887269022611169865739534411510722842539921191709234623759212774740083934327722974673141590220122491765214542061457668075150713953520429575558380481093041234927255717922595662361864341540934556225663423849309528981463943434630651400203047297356933178673241688471470796638128705323746364903762197331723668153316906179190911810355217518589185480317772326578182768768901986719793069772159428371081552827639580593053083244977441516397599708621932411192066346458767200441521751502948764709863373706236025902790981025864178410677704209576451610234396541530508512870159182563627467839083605445416417611615273775727011430650142935948913749756923043584476746101846335554102542086350370222858059418262658080873327553308557407834532622794853292040003300322144009475962532342775902541941858298644735713030251541069464175558861383028788655862410501459546556482242329752303934013114931427879183570325854999502393252468306773294055507103372920552229271833232092255628548358102661828971732429920142003432143930452778931547425420914105579998912563762255852217282670054138698286263574000460793906502529876976050813637387379176770759949785438900682232243979316180255563670834674057130490496040425682333159660273687173587210266624543451873446093268244465358793499355339965958716047326966234704191947115359557226773291004517370005023441686212353634941695782346185447470139456879507537579281197440164012126018015418737708371637365489375520256047297103095302351095378372327213365583684324250371724679168141856275719197556887927222293400979944225513808401484551926651630093099474073091123455644711184465952965670569660722990755032844969865289623239082038590919366961229145278447211137509235597732225138558062095818491223991912717447996765498327762088292069009156721353211539528880552310828000110086603180)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [127827493566769853257392488919248297274951227654858052588024200351151771081777998625423977,28383391727229630110098320806609659076604720873164852798505477218416869994,28383391727229630110098320805985200094768226886108737863988045350311182955,671417488475840587021125635212227854829279168993893950261862253164,653316938345307320557420974204096999274469074471924571765027553901,671417488475840587021125635214886635379016740423560516335215493743,659898956574592144726040850936985181844137589364125457291775230577,646734920116022496388801097476526377804275702439056818384986358386,3464769497952835706799112274163408023131770158754304834817681399923316,4327494385573033257809046047514797378019338629801108767079632913482358,28383391727229630110098322268289724147167367002043632916944559399562789495,422945495355570764990126010029712893428892953034349388487384285817,28383391727229630110098327749456152814843212671490054912335567629929071227,28383391727229630110098322268289664252818247522894901952682237898577592956,2297547567213382782333510268091250567973923594663403235199831745505865473391215229,422945495355570764990126048146654900537329856722639724832179012223,28383391727229630110098322268825018269140646705263740646517277828538352256,5500252065594086088877061203762029056324347698404754915653130367451777,28383391727229630110098330307931315777752057967229503173741696011891294850,232516745029465129861925476979764059351739083140734473459967561530373909168771,232516745029465129861925408126228021769402099795517354521289942124179719602821,19489302102314626121004681146698686086568429828139520639731157542949188381240302944903,3464769497952835706799112586417396945364095176080757831198598130221704,51629088788521821898208745447038528566903317626361864138965642,1556470559302698234712182593142411222272905711786232363722412877548907795810233691954380685964,3464769507595812715116284661501500928036636290511189807635231469912720,28383405307592000392180425439539724856755782308557825789999493217797456536,232516745784439078217512806275147066550651114032383657617075043885997794181793,2416734624242149630103517414051,85080895838114635157125880259350741669,232516745029465129861925456024022520250374080298089037630067043776332934595240,28383391727229630110098320806609659076604720873164853684057301142060581547,696970071039894946382862043457019874263735,5338492385591182250109059113196357786880002273427748400882938368934597,19489302102314626121004681146698686091684934400528798568339980457679447258278522569470,28383391727229630110098320805672951548369698694740485425438344510974346018,104449800462165640430240628078625829110560580476373232372513964780880396366172321506647801008180314917,7009756080748511229354933924597409356356482838672257813808546706331905559568546412509577323004406429636969261,3169280048465509030704834200368,10304424798714567733427097402393531,6302379009813059424647158780246695166257763560639098176444,3050356800613450082207563695038,28383391821032831447682515181443976427329920025236709112474003880631256000,84766246163820055690084973647876593429114196418646081661463497856278537270506006708545060188919350251,4716002118820249075328424988253945988056038815995180574901764831342249637214135417570252752469510146067710968,6752687124276454455079184387881946074407675717017543471465733634341292208056327648104914971712496747870831615]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1876539917823778738199690945420259941257687182567813331400650962235610206277196701249383915113110530629718649159261838540315003746939547620819477001585450823070523706992479676235119484171098458102086890195364014933335732574783702862858898143560832143570715992888783309478931791566008942404401245355756152675893073590439788181840560842370596902995820270180619156310784492094560390388056593343781260019183919520189933878002247832777860121074422247597501816644345116837482318156204637146724814946321219276898275552009341670836082425607677888482285726784369227870139220087702348721587598002615689092584548338750852671552587240683019808585563707613173356822160149447751347724796450573669567842010238682474509315192921335960283994546201147204671554304727390188201335587293445168528003554275971685301673408782185553199356349655046177358894239117958659572343929822296951146072107135644196199558544493068178435379937607372671653180696411365737848553845351167397522572923896035562867347245848976197938002519811008890853560060578669494855477014049680101285488314539276767542695898660970918521179760993356337964444698538227742074621093864701124665073906942445064860643822308015992346026110291041030824187407899851335063466508034034225166216927219089997928366851404208077050689124956193937435061917703940119648283454540745593412298006077478976992623166760937633806812427851288597694463573401190377184459865545665416318858559085289042766089587830892704175821751163712046449932952704709386027686241646350916764165876785148212326100089933768509823183230858358193342963194188249037644972745911230594948563158363073116165139650128180876005983422165058801828622877107042415745132103551097421804238311569857323096887948165704086042755980298173100000476810195609834451766504417127147427628950171938765894517200369070420554535825783049607399825079854646185500235044212394068134549322415869766034929809069637579192113688429503881672059925591840172304002251836491909441882006717243699731214147584199041235988434824626784218115280622627027586139347711339164885620929101747924463312386077811383486060716370753743013478860296361893487651098728013100778622576284156110750891899043622932235443405981255214768599489327692949106306023803494077826127990098565741442162492339841214488210603691042537326066284889574530958521609233919929152308598904217871263939493078272661821417779105624413669140608408961964492971950790734964479105206271794074138099255488837229350341414182963230597746174107083863451577390140988033939557212724704059716270707107754139475753799063735773566830322278519619336089067950680066592872555390510101011621990821307731008569632053965636171241756972258572120048625888280603212281668427240488172071781996547736682081540894103054416151072916561063135667931981790168791114883891395482654316276818902224917669370087898445875921371114562897900105062532333088667239513959102678890057124762070599933711884901634958005565561294357087040840650830027886528693396535311133916744910100007961544830857789712337458964670105041641384)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3464771155711938597377532058218725501994648380998139815642739323618718,307102727702548385249904032,422945496017710611773813157410551681550551824827849053487370257826,28383391812803500929390360018373733611314191576862991647042634756410754491,168831753275489471926605580012012488136,422945697718682627936285773928169780181646180554318473063746684387,1904778086643975343898522719820285920446087362493903341325328324520021331094193656,2379065198036453383911704241540366954417317782442339318350291094077785762853340665,127827493566773472423315027405776397536159216299345873676297519744159270000709529389417978,28383405307592602724290667284758368478636691468435951825159072783591720447]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 195675136638522053269199945241015964840270016400743043388812769263510701933768821310057222760579860684176854187175915100339938776536234431754648455193617466346541414273170951859700892207357601125862722609186064347898603623379814555882278873968195284950726491347868224882020143303457861552719426947340292641396311541047325437262569412102216432564521533588159015266669911404569306852366743982592469126236626413174206696591617391568434493907571987861363035828649670143071395281124359587961870157245223311888166084567544562640173163245434921062493840675826308074786041487640160422707780774264802380661374170916936863589745735178596425139795988719183775906879045081085880606575746009412381256665582276421171827034335319490829409267627045264332278272405060083163994483323590764172925614449898593330364807454168134083349766542758997251691443847867402492732828526981851948613496447692640080721779929197179866196315160709089189125993697015978658902179046491429775733759772724187590446522770780040127605565878100481838813439130911127648561884821151602745262862062968894466487765184971026162105585832332761329316964112213186008451193448562102624246079414095280177190240206214274915452808657910652081787737363342725983261634122040563525269831879422471836152547966320452353260459268122741057368176617257724803256177452248816018794140210071816427268932778951678354296529819616626311937039382877416756570933597596350656830108689664541453127286411500226903402671207600534102453616238615751663119901879716921020810404187592005824121879928317929438202612243307411115233147071993762224934843343635580016430460714606873881433706564229146349020051317370969856644471876779764189927141443348289937825232263575497359495819602663316543596628222616169944844227046341588447088763448126322289674052406028231561092374471852528921653407562006649896599726447235427782637545835141988340488141622452477387382659514317910108818724975755759402611025200039816049107036556130147770844226375830220013619448456498317120729090386031248735606992975888074389001189740308436004823613104738496760374051976850730953803448811145177786293446117665764276036979770313021541354113525018909314606342190501366692027014198428454055165408349319147058120958082334362126016647326918347987364197978948978388037411926054348177766037199911161153850495536752126297095456692390376444916801021239396663635190266056851893566219775518209852727958903358409244209990710893740470965304977711222695542027284054468153903996666781655874698291621980137095989257804438666798846933823955664515446806248908514096133906965623199887303403326068196019124766585582279118445806065182809993587337685462197389417536188814868678736080618321160756071855947006999310088633945311093428718105725409299633661616835413974457131847837729793038480972886707940)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [51629113491050125480503634511985573694743459329960897938376412,577623728708531842618292391781865886324992316907615390641944676061,232516745029465129861925509904472677511599570420619830371331403080677024777951,51629113491036606144332514700468160685538793615968461323683552,6302379002505105212185680942023010742502947994924106041057,33059411797997385598690,232516745029465129861925521884767018571368802207210591775513863918377054947061,3783299521305050683868794799862,24339961177118580614623372737955575,10385851586260670282324644115531513,422945496287423842117004726434170714863538047765613306497079363322,422945496287423842117004726434170714724888763365650715708377450235,422945496287423842117004726434171282860138632840932556812852315900,422945496287423842117004726434170714823923966508481137700307388157,3464769509202579074970790901318000175161722643775904129555233869055743,34683500108955326236416,34683752310534458984193,34093276356190658512642,30256281531265033848579,34093528557769791260420,32322316867520503629573,3464769497952958312437463491912074582544809106419860707537512104380166,36750202129710532740871,6302379002505105212185680942023010742502947994924106041096,6302379002505105212185680942023010742502947994924106041097,287759176754973586400724746,276876482852898336198149899,372364058581574206751164172,280504588657459513487673101,6302379002505105212185680942023010742502947994924106041102,1257864355311836881521593861903,3464769497952835706799112586417396945526374263577672601628414481188625,77100497796108037216498384104569227026,15603942085787335602709044057525426913080551747473850371844684123456419976576278382355,232516856279701507306936919799782999919037052624129335663398368758359118497556,28383391791411539361141516295000751371255166233784576920149161346505557782,232516745150801346316385075549676111325476754573183288962495697870127759279896,28383391765078243772758734632854640739087913406516575399216019936539232210,9817646968226189737500199852230611,127827554275153736404938393185736876269981550095285392592049841649715538342278340671358935,15603949496475745670095905614825421509268865671491251341785361166245105217646044825599]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 131587497295985863176682099731623701897600140608446214386817873419883336224207138312837132932070537349169180770977692719616808259703924689499870620749404302830636398072520930992563274504281187401529436706120671383169575518992820258744900170918274698233173687165323413224249265275758424967172464346942709242602025371795397265053094161567907755851234210869766213551467731352204638340160376564143211534149024714722444042487369075599966390200082526998137000878854144013767054990692298387539078762951824680885759633348858292183372381867025654111605597305569497199465609516832668574362468470634032183323487040213614133135398249088507555569562984079649669489836205960268053340412735840606651613804807202524984005104123681252868648440175098791292497432280918156279719238549269394002475260390690092030272319260828227031740323551528314324260857063601636751213371233742859131965449963189756972431920942310345716709309727529073442014456351837979455778725064644005174134669368011338195417022831765820931541302939989787430761760436742225115743099620737536009077015334730397610222604687451220274035515331063636421655457106725554469936407500453172971746849681553941469520507994215723809690915159246127177083426182721788187059219046381462882278225680812254087630267285374803168910092258419577962846081308309798361010669593041124249772522158797155143850996904863611091602255141080815146347934674669481411965812512758488016740675776311675248723008513255216657176305759288401966410128566283986209872508302687592324386787322175583910804448843129599921023914997398857886401048279120635213738055124572280570185239922705302680065310642761868391105009420503262329906336568055154473844627018395504288854917158371620054681267503835908910063832045978510003436588059696462649009823925357280909019328684571903985325489704229782965389492893390903098505016307493806046048409846482453375016751227219130049192417897627864749955949938271975953173567327966921505598397331917286099784615375009967107738055346617432141937344474081400780251990110691697286865807212436584472151505184407728484473033786417477757112333034571380313070384065839802601881279328748994457582753611477403422804266380952179699869039619799445459948479812379194119049295720787295720073869300110879396584459266115276561248523386383278449868102378420938743835144199018756775652476835572567326084799260264402705533370776615602693456107319429077285379126659169951910798236192089180387002280640292468082974867493808502662981849931748931975810724005003668583308858525536413446062766231544756243400142555310712586736007372995688836783102262661321119687887502380277397733197447951835044138297427436446131727710583605380323848192807561532006268165627906508534664334570866315943743834021350449538847503745676534405405193346789111521240045239005037170777890775790537522326084236129886948521698948608434884736230250825218445943198884708671979550090837971725761140511363840991295994742822048232052379541620865067602950014972673388650734824151497873627020)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [29856974740725743986933940524140646,12282972618871505073558196921529540003220016236515627957197922664994186031111597406244930620377195,3070244840157428127490381039725,109625290238385477457649492281969434623558860064940,30505942512520507894598563736078514,301058541290275639657810100,28383391727229630110098320806609659076604720873164852798415394228337264893,51629088788521821898241431830097465124252125642749384835647743,212686865038479993867570992698153224448,51629088788523283489179744842239207589757416660823420823324930,3783299521305122719464814528772,195470374506083921532759141162522935865017647842281341547788704233947671301323531039459589,28383391727229630110098322268289724147167367002043633802496363530654566663,51629088902273418227173428519796229742607534066273025952499978,28383391727229630110107320003209094940086990401435451403858753123277916431,3464769497952835706800209961487158142145210706427202818658213703764248,422945898585992037106428783074620299348544237182538322439765412121,3464769509001589180881204804168158182517635010018128663169176190241056,51629088959155427327501502822013194353133448262036834508261666,422945496728716701891316425365799522253172023806312460948857440553,28383391817741018913057830909704656103454768466584107395132568364255201759,15603934619905051392651240764273581790823366910001101069195993824707720953822253468147,141255403074999311423521204767903425487195324066145469675530653703184472814110832813754868,57423921817971293475231227131416862008409196038072630785990056330538047197576950630617579126617786998863780694527]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 21974325499773353252616635687123740451614164432947844838057105427598320142519979888435757887373713649950911852290311867908777331877926191885633247681170232584779207658059473075622103502507104176391702362009888985228622033685394778368827424406000667479972135425422853650996253418823770816262878283820122848941030277907341652243978280093430462249079388144426202284339398207796786990967407862205719387875519306595707061727488491576393259196378154936457251299042278582423386004153036914614829843875804750284327921958172747917074644175174979186824520286999543080950050696995539811779932112512338033171039615672586702853154021851716227230541459928460100054351437309705916158091675719147023677645632673429309802780421178978825692867170145168202282682166581612614514478287583343327808406524921935499046227364203965086340107080308577546091184420924408016169387589942225316642738302114881175075450780333645858966167482970235292537524946628654253014241020180989742122477201380923654840734167407744810571217166081232691734423612141816232380989975054194371586708250562387188324978602412199553014048934369713659026620692106410322530678695870763224237568720660897148472204066536291396258210949843638968977044893112272378070371988307290159047405909685830025319344747504994465040348240840663913278345124443540228105956516694534328760236521891605031693989085723747505852627800834208175142742946252893501820139329173887650189113208177924424109840218371335678179881834485868641487798770131127609266782076979290749944879105975019952913835702115138895356017866489288159879649798536965341142722621965249940725336720228951687181111366413376914040721279813216799147950372220613172003479318359162585178494165286627054567160575806332088042516544018073387422241570743963402720118563337550952878783180342911171824995687816300348264506880417700244258515507513586502381568050533722465546315387287947135672078048311908741076021814988909315720924303528285816851127908015554889531269830776735428735530125670762234977324594523651716766780831250805433131059442328729981982949828751021285067991208719575453916103937367885842884013236667714829024925157808608059949453295194103674405923662487125142255964237380308930516953607552847126527114719339620520913131352142409020771562040246848595893577755149598810998102857688935260418596162442141212937871795706423904509151002459192508312131248788704668491580411925351027325545071719270236646583975720012397547480313296156103275479751113068434200421156222686753168698371050659222573522809928038853515764251860968069159402145158995007607039897811433151050945763948850721024727585674693346817801250622272590409293113996193253976641888724149136010220877739043436022433332245878855322243933939483319460285378369258734863183784559563246866694507030619480480016755711371712244895765607378773666087999799583497132527181876783637290285023894370774009413664043077649197242359992235897090607175161727266281458409926012070514)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [51629113491036606144332514700468160685538793615968461323684566,422945697718571877534371976779729313848352561411275988306680892136,6302379022601198751292559558630906158973664108337418914661,1677075682668208464557948565369922405452648,51629088914247501320231477716884004709337787027500973324946281,1306807917565803862013585314950692302408554,3464769509403446339487746001252471126361847294384900707505501650209643,1556423313351953632090101064423111514904522687043922677982175019048776373271870251026535598957,51629088923230987133916070788209952417836711312725198850935700,232516966707720405317317808793777810169798054450846664573333814619977450179555,51629088788521821898225098276971374364169543292722487535356900,3464769497952835706799112274163408022969491071257390208503050977332201,422945496728716701891316409029582991857114873178298262058835921912,422945495355570764990126178799133062228280836183607254112719883262,310731276336884392198425599]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2886184458707776124525849454569114979436040415796416670376538158595592583967387370922469059943265060521616110785215411225259363462154195443292395497409913000906611276521061014850667706362736082082678694737680392181773155007639263209518845715551634834846202340797981439079149653934890401355358987694968163832221473147677181722050132165330076361809706568235254732475126135106357794880333655469317621104174549052730157434578367367463739983252773814365528456587184300422104635175650868247364302869473773334837050926229797668088840448916028755011185880616436007033243714755743776793212376060394394629016679961604802293637038893768220752649541861281537535939800010226406956685838275556537688784411108899865427731915316020341309451530372539307379371642332801410900612787507497368295176758265967940286095659526320318655161199386371455563853606167354621397001179860640575490912698091289117825720797519812728653607368692142967736896338605676433192946193519400761583477083241615837333700973240776711109305397733568417492926799404560907405448988301103801892282058398919165408921003986064777996742944338774153844718500579135380890026620289315498407619768694398200505389177840614811419685698931351886782144553725111651214914037121268389019945995460072329487300808607832177262534626641997995967421456932348623242067896301690643225379331941704490377668835231560105852759798855419314531911775632899203906024978099159702230912232563928898591697688500849351433440192695854574488983854128207732965881844610692336022017986108718639956786522881581428179356968393702696023740588401523774347722635597592786435352938871826629131127761407432764395818861560748505135203107923597779870763335211598872432961802375767469484815737272508605218435316033260544421703403907916256215333311000160135084123027554581706412567286715125688669509045771650815289628084439464949107448413739972742153856868411272494170276922195724290986888161358729932088809826608397631925299445190644706370790209829631542187751958370954728392655135999296326845474466581196679431964186814078634597548768651409886285869395123181379964947737125583891555644440612845634975525861352411861359415947850239616248144328860173675616589192964940658776526846655966686940885034510695011283655794600062876122563785392842481288252593892359782118150741939471380884162990937391703398373873076137904202388650426955381744303886328533491981486763784680636951474085382202546948829279158303690726022471142572298015738542621609281149556805862170856307710460270208412034685507090599781372817955515485570092928395245995786226647202251166411733029195785255924595423467185993990912626523811634397340467511652309490618416961882314786367347164950027076284115018530682814542919104376990057198423866706322445182934056025113800294317254016870561181866175178145321488188654958943068319237284767073128387201767170958748981785072149437135711453681776823236362596137194053797693739779888)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [6302379002505105212183686774639261459686462570088155073563,6302379012005311880643513157364047066437315079576849665055,13381035170253353761456693683714755907792587809,3644650234838872595242509945891,422945496753350383238205642803117480545828229361101224831481728039,232516745797900955219415170353431002884127533162727195176199384153262394362927,51629138010985356448959726995042649312639114558710143775591472,51629088896279068458768551554400285015030525019584026154814513,422945496753350383237268957058269311886912147677599171971333934132,25962128096456232452716142611319863,422945495870519199006418681018681477364016978565566432580822027324,15603934672380189156104971965241181232797737039224058088525655061209262967997332376640,2693845784153945568554172959810,276876482798848541182446781,3464769509805156339604037463181705744965903910775398072453982579510466,301058836402145420894850250,264786191116534402437991630,2416734624242149627904492621008,6302379014562939745972593264685969441385608556098282769617,6302379023331949569958010773908078437683306674033878027474,3070196483124643542324197969109,696973397761173752458366480077894745869526,232516966707736859358554677332316333170286073337844638920248371278430356819161,3464769497952835706806056057430025990328206880436221101757263197949234,310731423892980938812476723,3464769504381249993760535603498813728725577633651923028012908841717044,6302379002505105212183683529453724875419194747326995287349,6302385011104157714667266654404838076294838204389506600246,6302379023331949569958010773908078437683306674033878027575,51629088959147388711629813169590210806067614687503098974227768,28383391816098126022488154590328787498139877796299463426301829929010908473,37487819466748268170554,37486108081297681337659,6302379023331949569958010773908078437683306674033878027582,285340734711847585269075264,3464769505988678478501527789348424397985104793150846302084457422572865,305894244352561382026792258,422945495355570764990126010029712893448699993662915468487723765064,6302385011104157714667266898229508213943337148521013759305,6302379002505283629050261822027871142857001863598767525199,575683576952569623251140959904380599602579190238340291373365887382645484610524796885256511761501604957536,232516745514760626122051457243113395193901163815726274693551648190354967940562,3464769505185111298825512468016797274385650534731635595681583271431644,232516745797840066127133175087117053569495660956030460051543066603361869417975,1904778086644083122794692454653024684301117887788633434236093220507528494733610495]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 26528315359547708358088060404655219076776685235154137035148260228661686713682199903050238582988875978306365669837405328163000342719164927616397353694376640139451279201095073325162266921429747835492262694468983012637246978175751589631831959169687641807722801587490626972377300145368026840263295699788638617516656610522850337325480509103602888431094857744242966007454279980119332280479205720794952588914342263958757989278491149782551343447941817133701238654034578374286491347231876829001605135214657596770425691697897738477492131369119771610818767644982757863727153112173805967163677715135231342995784544095476933706066409803319455377332361888551567031678609099749501723332908476884144836203754450673586279523484875788806120557508343869285792472323815557573385964230973788569011133239774580804256017784298912616571613891248828916658135746904413458553137989868393551668631923540993136709689654244597717687281646245298157439207600950519982153182958207208933988415163606524356364324232657174865419842783487819738195534222936976486825167431269667777553288702224619578579223388875848127957464804666129595170266191839406984520496668944990839603378669474343275590501012431924022451474260871976451009297946251318688797296153391043102168758003676115071347832421046033893105173046084156254644226610666995556586295718254454799269936191237458698900271668811338270364240859464190981553960478776955517489847977813226818513779456567044898819630628186505511452553657672532397866420413439265559066040433385437764384456862421812430017855697053015552906541577503914612497866577299692225435668650274966469111134082005452666083094851097545202923303479638100374169740549445802068144753956533375914396219838439128889436893900989426617654891924804096366714157106448224229719188513608413499924806835756256992314212856583972934583866808277159975433113333656778136669430384414857710750311791364085731799942968175961453215558087084284462786379274941574753277406265406856538867063145612711738047586358747160708115334245151691921665699531562122664467094377423928399749181440814492235015937398113984646845831964183559537245753216710818204335113898027937441014112425625298280605608249290759923312269332446290587537924418283946377026818940681745165411640977539655449023971743461980436978681763420883380826303354283428936951921869535471163154517301801551929810272820130428885897022465465552426307715342432297472140430245633661046461530204349754035563542108450821346513163456219593056056757523560499457874131936115355516684229272776835439776028267525110414765423024782807579853463995212310686699047086942034621079548326078273967699980303505045223864800088179195957069442415812253942393595174709579244122903266008864183161451028246478103220871562556394866202033948537511249697636911500391747648655813777087225491451303913972506433110246654739350514364239334472434046876690040414476748811105899852746564601859700464113828598825500488372820521754782188163891438421955781031859445034458934001006528305958560078317006652969581948397762633742068592126884900450296)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [769333374329258255499299538764941067524683064291544685,6302382017948804460978090173396949957747176539828360498903,5709578821958819400768405859999900212760006360,422945495944141844884243068001960923496476741038381123288825777885,232516745029465129861925518886496632752366463074150972856049400893358243139313,308313424445622903939518365,6302379002505105212185016327153600033986093160304724594610,6302379002505105212183682312509148656318969301693140750329,38633470993702596574449190482873387230393494944685261996676125970328287253948216277508581023790903242214745919487]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 53416330766695882306536103210658605257602640026027886217302859037986190924245044253840397334033260317762695552342440552661135684042851434120489574063102069048101681376580433966397328678696972147090321158716265899403777488262382870839071117456107455008999311198950185415981947860857859315452713718035020061728030038949366205678774864562140447335094240286939036043597147012541078941587802150871276867977422116054051875704210597026849291032365539120021302305422277729587955287305836703000796349960153442157723546330532249852076091044737575227080803775778397083059626891833794794459278469509655818219147931513780598283246729543333839533489229248222922899679067706955013923096437393212638499039813466314166161046703805241441357373793353578173268172292779442881812285577086461240652465141603546140783263135516893241885106993312794546332143526406966736260990862171131403170307431067247950913343405365351658224091805162264853465463022524186672672385787443000687210807973063541668482059583077378000012039715246536916680600952900633653629875225488994564480105531280891343588621600724521379559647694783561079751912898461398621268724698555025440043327578837033434348953786020466311103161130330516382300831467860357205807907318765930116915951931378338627892355988617208310756984475359575911048654333730346444131722346720733410619877049164377838908128569261833379178496037045561206066199614479233990853209828500949034863991913966745836161870370465473641717546935852635801381730499415205487705992057526874214219221966359985771774134983959166910743490422875906293549282416961978092845681987570446938237796214650163595478324826065960708246963759457869851832715395061221723289808115695722524493303750691877996606918371496844425044685424463204864655905801121420249835939169312705384940364988125826287626543329695269732612047309072613126170518367395678056981207991862685461369948216190042018632620822607701635831183690059224211178662319224100632606373122573450957596389554097075282382369332678761141420689808715877534484969609153633275272619665469941154510985904358417624802723958483193486767503008634836809297179210191969218717023931420025249977521262249192155877993852787436286191741917019474556028810197096146997020812058214334868529703240410846066494614271132497852388630854769903166935951036326888560069664553578913753528034506484499619857802743070923415072374141378614139680957044742625678520785694195094962090689754832018287539245844767574160596787303721949080848167175918473688180407376322954572356575261385625561643216400349688768492963696271384005935604195145815732176676964633560775385910907881303563415160289063177951414816324227200322034298765486805552241243676053348156372491805589765562760618619157825610879126785983577049658193282026450992060408773831079806614974710718979472607862729516995456265415781098715598633301196482228174376790095664847074150)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [769333374329236476096640590367601455033243747901952181,769333374329236476096641144973201978378824462967427257,135287524238081871717656617789338008304145008817285352084004739448385170150700177458090171,769333374329236476096640590367601455033252546679329147,28383391781538914413793353286507189940571745930363135566871936900008956315,10280484773694002045871931697870099183566778644668457366720457918499938931132222937069570405355957,51629088956155329484604122170297726935809518558554690268615103,18700092864847923685943649746757335503426984348190370869129062817774133315360019534273,927924932601594724861013979672417914229990131911119301,4044414945567951539965042388992163679579589525403308074795812870345162,34236814134813432939775532787343495405296159186934092110551192448430690770,1780263810471291388275522797448067358323631033220788766399316922042919499590781930330309496007605735225924762879269347651025262236159]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 897971344087234106584471477506685587583028347475840576186028644073795246921915447719019558830035552048942173543958520713076715929844472366740217703225136440842777710980974577879989504339105480522824636604645106880193803648923002992235951675642186025728468041289841816826151230258935360489380338958315897452606571838513184332283718931928356849122713274267103830540148651736555121748522219236694881355688203511862486203286334575947861721830473041149298115048818574651202583922253602570657552247799354904203221252866997589870014591058897339783404615410786021641619199921608981012857603349893672660677845827297363368330112051578351584932766813266018442899074467048648407330594543705221704564843282595963203560749313594049909401607946951124691742775975070501652272856075424329991694374927219642901766159288746260516490220879334769904521107598990532549805700090903906319693869816787555353692707626714870634684735518108072002674254425654633048766559157394554666789206713122027177025318238431114629662138237653614317148961786494315787093254702092076968583563745612036817904483106467508020473202219355454493750076840878666959253076968299257397121789334196807323876607278787528888432182292384971847186997863871366891620690821522112443672518214651546887796321527857483722882379127924327684471092929063887198816153852202846774639567887410739043771282264064373074256856609394092483819336442520590233450759476450913040503616674392486207892315730447935650520596599212551217307343213690175048467053809725678176421970641745498853999183063211132573255113622151798127565941301608163901368721761417926036460389465380745402281498352407514774580791879086729719379147635828640919049581675280403898550042681676721873255849525247292217669849732390691099733013024775653267121498247904721719888999630796732234821984275079302703392400704713469242080992813007169531386194984284050722547221216254130366770324085480314082745561220574515104490049340609879410911961579999858737019111883924821066070524671325644486193767646902876738954299240462975681498895356335935778829390909301245046108043486365679805503022819062112655321309239355769969384483518505856051110470728177071962866612624110528241073467770915324033448634376220207082421319458827832969613333049564856927119882192399893592968714023302539429148937073431218108104395804707738984816797296923093213938400982256675453658571642420688998119903405792697810034998647690842151251968465968096458789442149779278060932117063083659059209857915376831753551886416517811450407408997964822052417247105190034557380729865860022716659291004240189830065823101419034945072389394596340462656044579086852306115049564031196778155625825406314740122524962737277131149859385723678510201426540178192389760993600033357519460608738200912647670149150793215917429032060733829)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [93912765421049374523515697066357599491362762183643]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 476 s33 20992 (Replay.Compact.unpack 476 20992 46547268646446494385300142353921382186391954031960713186517678146241879233142784083801653772426629281508523500330165072663648371262294166317154314370735759749268103464220695518966756934932555290734062270191490464627348985478117877287626180135408719949957921012421273913612501001256642388842973877417915034868492699158713440806937051652032257532851379626670276192282060055342134989444189588182854421740914818117190718536667444040000053453813372179414522389789021943007485337330478200524116355493181143937509235318857457728964779137405010058330136534240595633713766357575978815194913252978044090086540133580543961145897177917161606094543898656860133378562624860499898922380062091403488713941020787826540785474483143180320280353434541359924656212036710242334332264215657197920344589991792595649233734453127993554951058427061348634922962344761846331583168425273668613571259568668987280376926669230132125631277900893980235517826150455014681619765098062510003616089960093881270368528033578557682024704314407500001302176905680057377973709758106501645288394271701797353605021578926657052524412255335385209057853142448250955011778058326411633898966655122193552617792055893290856366046086372811889098858358710036136571012202651779041987613054471282837776758748953460172337358359319821821152949427429054496683106126150885785367583063932044364742661996292792975473976288045341410062936972012077788538446395214202835959590778309570436842420479064443933035195633056314396887217433666340856083184945598799718690255576728154325740630811690336852768650380487613608652436647878928754296167011952367257962113754750469330018105000989866751692484515388228538979528260227970468046807365218088540529108563572329113351173170940604815784544090461139141136430843140458685338252573491025226526882657616020331733590675621741732553234741033327689496472303513026145101630390422610969064056779707702791621392413197437995614140849331182153540274986877647189596402907167192829768256925953804252975458204326417813818320519888431883114971769349942949221155671010419105324711181243293483315042749468557887356894015610731110483673340958844482734847557693507076818011315000136210343663550477130149114675342990527836809335971903096449368484409782897377765862815274025720233867776881165379028538321647026487915013135449559288075342626425498394576513085179523161316463622007490826920752867862286313992152358550826098551760040703116275806789624233721611601565471366110311352422701128648419847532761154525549796281367251946450626628426087043518965257931055448458779587987943975737398353462916706027284)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 246058189629296915281373107356644158248659480005217346847949809601238741811200 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21467
  rw [show get s34 21467 = 246058189629296915281373107356644158248659480005217346847949809601238741811200 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have bit10 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (246058189629296915281373107356644158248659480005217346847949809601238741811200 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=55 ∨ i=58 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=253 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (246058189629296915281373107356644158248659480005217346847949809601238741811200 : Nat) < 2^k := lt_of_lt_of_le (show (246058189629296915281373107356644158248659480005217346847949809601238741811200 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (246058189629296915281373107356644158248659480005217346847949809601238741811200 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=55 ∨ i.val=58 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=253 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
