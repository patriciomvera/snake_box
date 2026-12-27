import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 11545744547843)) (.fork (leaf 20342374440963) (leaf 37935634227203))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 1105927))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 40133852209157) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 1138699))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (leaf 25840603766799))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 45631141994499)) (.fork (leaf 14844950634499) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323)))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 117108257235091))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108525670533))) (.fork (.fork (leaf 7822230218758660702340) (leaf 1237015)) (.fork (leaf 30238650343447) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 7896026205551422750854) (leaf 1253401))))) (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 48929945346069)) (.fork (leaf 48930482233367) (leaf 48930482233365))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 119307817394327)))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437539397651) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120407060603027) (leaf 120409073885339))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))))) (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 18143888236565) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186381) (leaf 121506840682637)) (.fork (leaf 103914386137229) (leaf 121508719730829)))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 18144022454295))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 52229017165847))) (.fork (.fork (leaf 52228882915351) (leaf 52231030431767)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122608365609119)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 1318945))))) (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732817)) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 123705863954589))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528894275619) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 125905424130211) (leaf 95119098552453))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 30239724199971) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 8486322024707295297670)) (.fork (leaf 101716168335497) (leaf 101716168319113))) (.fork (.fork (leaf 128105521160329) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167022243)) (.fork (leaf 8633913991695749628042) (leaf 130304007577771))))) (.fork (.fork (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 103915460059277) (leaf 130303739125901))) (.fork (.fork (leaf 130304007577741) (leaf 103915460010125)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044)))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349415) (leaf 61026184060971))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61026184060967) (.fork (leaf 61026049810471) (leaf 97318524510351))) (.fork (.fork (leaf 131404458762415) (leaf 96218744414351)) (.fork (leaf 105015105904783) (leaf 105015105872015)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 1450033) (leaf 35737416622097))))) (.fork (.fork (.fork (.fork (leaf 91882494582086001678942224) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225610002467) (.fork (leaf 63225878437907) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 29140480991253)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281)))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405433594008)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 138001528627387) (leaf 138001394393259)))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 105015911276699)) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (.fork (leaf 138001260044443) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 68723839311931)) (.fork (leaf 33539064504349) (leaf 68723570860085)))) (.fork (.fork (.fork (leaf 68723570860061) (leaf 68723839311925)) (.fork (leaf 68723839311901) (leaf 68723570810909))) (.fork (.fork (leaf 103916399599773) (leaf 139100906021037)) (.fork (leaf 139100906021021) (leaf 139100905906333))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 34638576148511) (leaf 69823216705591)) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 140200551768223)) (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)))) (.fork (.fork (.fork (leaf 9371810785588751548574) (leaf 9371810785588483047582)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412670170696942895236)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839118407))) (.fork (.fork (leaf 6912860231) (leaf 6912925767)) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 57729796874311) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 119310502125765))) (.fork (.fork (leaf 110514274869385) (leaf 128107668906183)) (.fork (leaf 74) (leaf 202))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7181279307) (.fork (leaf 6107553867) (leaf 7181295691))) (.fork (.fork (leaf 7181393995) (leaf 7181262859)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))) (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (.fork (leaf 51132727140427) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 121510062301387))) (.fork (.fork (leaf 114912724082829) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 123709085524113)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 1728595)) (.fork (leaf 102157552558725185994768402) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (leaf 133605092909203))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 51132995624981)) (.fork (leaf 51133264076821) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 48934106587207) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 119311441649815) (leaf 122609976533143))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 119311307448473)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635)))) (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 68725718605853))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 123709890977949) (leaf 121510733455517)) (.fork (leaf 139103053766813) (leaf 123709890928797))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018337) (leaf 106390194929471083827036192))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 141302345490649) (leaf 141302345490593))) (.fork (.fork (leaf 141302345474209) (leaf 141302345375905)) (.fork (leaf 8302034753247350751392) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (leaf 1876069))) (.fork (.fork (leaf 57731139264549) (leaf 59930430971973)) (.fork (leaf 59930430971941) (leaf 59930162274341))))) (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 128108608413863) (leaf 131407143297191))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500738633))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 59930565173323) (leaf 59930564976683))))) (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 68726792429645) (leaf 110016382146554406048989228)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))) (.fork (.fork (leaf 9298226494919463764140) (leaf 1957999)) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 9372026984762366017742))))) (.fork (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 141303419347177) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))))) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 134706483732693) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528440377399) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956185273) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696187)) (.fork (leaf 67627683373115) (leaf 139105067229419)))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 141304224653501) (leaf 141304224522429)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))))) (.fork (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 141304359002361)) (.fork (leaf 141304359002353) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (leaf 141304224751841)))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141303956250849)) (.fork (leaf 9482770506747171700928) (leaf 3162371))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3457297)) (.fork (leaf 3178773) (leaf 3195157))) (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3408153))))) (.fork (.fork (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3178789) (leaf 3211559)))) (.fork (.fork (.fork (leaf 3227943) (leaf 3326247)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3326251) (leaf 3211569)) (.fork (leaf 3309873) (leaf 3326257))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3359031) (leaf 3408183)))) (.fork (.fork (.fork (leaf 3424567) (leaf 3473719)) (.fork (leaf 3522871) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3277139) (leaf 3391829))) (.fork (.fork (leaf 3490133) (leaf 3178841)) (.fork (leaf 3211609) (leaf 3227993)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3195229)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3490145))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3424613)) (.fork (leaf 3178857) (leaf 3228009))) (.fork (.fork (leaf 3309929) (leaf 3178861)) (.fork (leaf 3244397) (leaf 3309933)))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3391859) (leaf 3424627))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))) (.fork (.fork (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (leaf 1105931)))) (.fork (.fork (.fork (leaf 1138823) (leaf 9663807495)) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11543085063))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 12885426183)))) (.fork (.fork (.fork (leaf 12886007872) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))))) (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 647179)))) (.fork (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 100065222246416)) (.fork (leaf 102264245534736) (leaf 105562780467216))) (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 131951059927056) (leaf 136349106503696))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 94568200896536))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 105563317338136) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 100066161770526))))) (.fork (.fork (.fork (.fork (leaf 102265185058846) (leaf 105563719991326)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 105564659515436) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125355869110316) (.fork (leaf 131952938975276) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 100067235512366) (leaf 102266258800686)))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266795671606))))) (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (.fork (leaf 125356540198966) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (.fork (leaf 139650191573046) (leaf 105565599039546)) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 12885549120) (leaf 13893107776))) (.fork (.fork (leaf 116561118134336) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 16107044943) (leaf 16107823216))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 43] (by decide)),(m.upC 11 0 [9, 15, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 0 [15, 12, 30] (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 60] (by decide)),(m.upC 28 1 [29, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)),(m.upC 28 1 [30, 24, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 28, 26] (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [38, 50] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.upC 36 0 [38, 44] (by decide)),(m.upC 36 0 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.upC 36 0 [52, 4] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 40, 34] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 48, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 23 1 (by decide))⟩,⟨(m.bitC 23 4 (by decide)),(m.bitC 23 5 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 2 (by decide)),(m.bitC 26 3 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),(m.bitC 43 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 51 2 (by decide))⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.bitC 56 1 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩,⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 26 0 31 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩,⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,46181904453644,46182978195469,81369497767950,151742536912911,327691245096976,433244361363473,327692318838802,362876690927635,433245435105300,362878838411285,433247582588950,50583172648985,59379265671194,182524567982107,59379802542108,340888606314525,464033908625438,464034445496351,464035519238176,85771840229409,94567933251618,94568470122531,376077273894948,19596021797,23356477478,27651444775,27651706920,23354118185,27649085482,55572729900,53959954477,57720410158,62015377455,57718050864,62013018161,230919187501107,230921334984756,230917037920309,477242008440886,442056560644151,512430675628088,28725121081,24430219322,28725186619,28725579836,28722958397,398961164933269543421546559,55572860992,63089053761,55033827394,63089119299,63089512516,63086891077,34536232497912903700551,204530908565576,239718501879881,204529832726602,486040249208907,459650894303308,521223547293773,521227842523214,486039173369935,521223545458768,21745864786,25503961172,29798928470,21206896728,56109797466,59867893852,64162861150,55570829408,408630210234900743977504865,195736426352738,208931102888035,195736424386660,208930563919973,477245765029990,490439904563303,208932176760936,204533591281769,208931637792874,490441517404267,490440978436204,244119770468461,230925091967086,244119231500399,512434432610416,525628572143729,244120844341362,239722260697203,239722258862196,244120305373301,552018464051318,521231599505527,31947657336,33021399161,33021464699,31946543228,31945494653,33019236478,26576785535,22281818240,3664450022650534889795930886273,67385331842,65774129283,65773604996,65772556421,66310475910,66309427335,67384742024,67384217737,67383169162,60941766795,60940718220,56645750925,274910391472270,266113224183951,266113223659664,266113222611089,274909317206162,274909316681875,274909315633300,257312835670165,257312834621590,257308539654295,556419732115608,547622564827289,556418657849498,556418657325211,538822176313500,279308438048925,266113761120414,266113760596127,266113759547552,279307900129441,279307899080866,261711418069155,261707123101860,547623101239463,279309511921832,274910928015529,274910927491242,274910926442667,279308972953772,270504289996973,556420268658862,556420268134575,556420267086000,560818315169969,560818314645682,560818313597107,552017925607604,552013630640309,30507002302834934255472677865918648,379611858025047785011482810,2317670402008590994683928187069,3723878398533908715133967536319,33945864616760112255170,35421892403824187412677,374793864665728548109258953,3169281252668854065077653868748,27451673835331179581647,25962752021863695240977312612389072,311907879299243541086212306,23909610725211147210963,6174249172,10469216469,36780085463,38390698201,40538181851,44833149149,7248122079,11543089377,37853958371,38390829285,41612054759,45907022057,120960507810026,129756600832235,116561923903724,116561923379437,129757137703150,120959970414831,129756062912752,411265404080369,411265403556082,31289353326164871090419,33650680682787769553140,394124871286943072905269493,33945864629959086248182,472847183614199,481643276636408,468448598135033,481643813507322,472846644646139,481642737668348,516831944216830,503637265715455,516831405248768,2525699939344351588937154498817,2525699939344351588937154597122,25962752060549764262585005237047556,2476167837747515523381427867911,110874169608,86178107657,220047817025446136090661130,2079965361398734984301899256076,3109892780192054758674024435981,111947714830,110337102097,102820909330,111947911443,110876397844,696975387951878086046353748768247048573206,3050432971794649084212494340375,3783414369405650210799482769691,25475964284228668315065503156441374,473913975381508598435877151,494455678061052546466844961,2525699944067294602927847313698,2297839181240535331792960917796,295012731600610359648588077,4100197654363700845708936089902,117296390357397353511685126152612004619517305622831,2476152119350389026202514690352,2139382855178826834701491671345,113021456690,116243075379,24989077512599129068293972283920692,2416744296976998214624686018870,2060145021258005580073207730487,696978715322273208257674721511243397075258,36750364204313750999356,295010370147117758516138302,85080409585223917500413821525277937983,278084965896596592349352257,2228553225847193157073919119683,291386101679666085457367365,3060342529211794655077981491526,85080896343200216257398988732896514378,2198811229291259196762999066956,110339330381,102823137614,116242747730,102286266707,113023684948,110874038613,101210362198,308311653576219430940381528,30550979072081988686171,102284431708,3773395991840173693419877044573,696981374102783336584288512231770890441054,30551231273664879989089,232141651959884456358908258,113021522275,2466273990020326973536880857445,110337495398,696979375635865440794415236090395668844904,1862087914042038434918423728490,66464969889521584183671066191439466862,478750269027835068952154479,484784271504135513069195634,3723878398533872666537954611571,3819501137640591733,3070237586602510439716137668982,272040926715923665818489208,2198811231504886504404969623930,3080149578105511013968670101884,3783299521305122794240196153725,2466236504464184582819367489920,470287788290532664729211266,105505984899,470277161668759962972721540,67797605706495997883648211980384342408,3070244840157428127491185906057,3783299521305176837435724599693,85080896432399607344244718279998706063,3763492480381354750471275680144,111948763537,301056475002715806500065683,4120019211105230444883934450068,85080896432400817007898058263906488729,3050424501049752422387882791322,111950074267,4129922732009881355041239863708,102284038557,3773381483992414502928971338142,25151356591633120091278263918104993,3783299521305122734857978089890,4169529558678970041954773569958,9817300338970708342938067867996585,284125610047548079492993451,3723878399419406515654096589228,10385831768338971542009828030419374,33208120860027728302511,3179184781248341435960600039857,696982703330274003277621201394617241899442,3050428136091370625695795515829,10304078169458791172989369094705590,1733320387077744297390018793911,19554471362786811105982609728344504,696981374102783336584288512231770889916858,696981371668389068341547113952125842887100,3763492480381408740881655828925,302266581756288516842918334,2476152119350389026202514788799,25151356598886822673028004585443776,3070237586602492414317411733954,3723878398533908730519077163461,25151356598886822673028006196384198,2357267558304590876233798455751,16877015031739133515244394089550280,2466264315366692662606882083275,86177976780,356638134624984820550341071,11463808195462144944307261093444652895902634483,250271259014801328384217589,24989077542822864908519858592584182,313127431740630872017408505,70456386216624323759461067773664432634,372358007887384040822149628,43204940494870398008804077117526118910,115170382335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 177616895508152247056545074733211985717582009720164125792773008863163823609947866381197967651426110815786835522356694827220168176508246417804665191802745562304714467442946436055372800970457077630270795402068702615953820884925971179639734340737654788837278635983671557272801071038348979931404914712117395676463279853731277816944819094810110948388522748135310132965504092046948267592458513068253538861834841243297934934537324608663979851666825743450915990403266962622974888620971308715435550316690727774520137281346751765524680439869557074428416383791812159213433404758424970737055501331728216862411443346326207128978333243572932196139571391161408076874032426076495910913276600114707402625949248641930223324603655150421916241221499128951960571925488664883720779059108535468447375570894583808527588032128422450856635597685625532344134156417193873292531234083357134913850445375329072347902927374339322301307546330955876359536184965304620555949294818199513873932822847726732606201506814835535780501128110514509204748659424202397282110628313169967475474625423774137459581485894912229178062510050377551238253304023229014897816446070523270143299802747513374044728189573915730693419327130382454327494843214493921311269228878426974894301056384503433528552014208474641489540021657734199626915606671992333815327622422031434943116981716001189345654785521829408105080579234638308286782790764491849980772926939035078228069636481432208920941996342949369995834975196514280259184842582225357011288533478210132361234295707812537103055564017731519191097756339422526329588876370250899490479029802702924272507565030009722029126301634829374920879348829886706534440669081829354237961483756625162752552676876678409758971629092607294643716388386202337357630164874449788488598730588527756091842806811023988578935281341814683512950066977442321565902987208094726281303431644649999406406000288093018381699612308867029575744040201945535137386349731825605953971682232008048570645328573075815717000265241402285889028771479471584883438429982664583255725892876548807415325069616869594543900306161730993789730534800775499048344307493626043279716153048509013061057252372045694307391891719442012978580570999918945568799666236840917890012387568423046020640977413114967319548924867864841801957893201755383850147638557055134099503751350062121810902701103245340719220974187687223100571279077624603194193200728670559962617183456786555424727084123315808687623801268645947058830275942934573554973022479027365767863311157699742312227883186364821144683517272364083019558188804426889927048999127229884945251425496697694244702439984248415042694199384525389319605711188331959820248927705669771521407485617527920017048144297076213540357131884009282396121843385275149311346071031779156763063900141343868590005729374923703194692349373327434912851734866658921614870224885062206127782030293733107534804485504296438266924566013400952828821696788755833542225469737173864897666801253129415122817360097758303040923039921778915917238952781713354254973391360724081226194969821661543010616095353409627173902980120231979570025951501037120812715188548497757525835666705503532034846538259582392530767069793855622450066573740386343503838492627992747258751627400438832658548211647482562666026166137313269381712672846430854764145601448515945981629093979548926751112690802851676754033828203543138137896082917080968182245056882483862833383387697538705607266933148379109346169638399167634418151090598737705618324882128747875820269476024861036377342756178669427564800917304653454821072804533256331865014399573066274342918288172976113141713956610372633856132418012376071980257125373313995473356358000908847553224795735931376740391193111578010695346828061872870898079160584365184473908965179193598078601943952492112536102490631998409488867754968555772026338938469799224026417675309974350047805515548143909012413947118275479784230985245628683532906272595102091427677521153635033944872385602179239967809972552224523502243975683628091137293297960238830283188286582763012492057229075503348655616189694542237301895214023908354542556343180816576772727541744087470066479538458965309622010647138097941287510883311382147382921895062669185296009540412391688409954666114908684290)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [461828554846790351815905795,59818018515166774244110451217749119495,30992789678531565930422283925426697,3119763659362643182765442077195,30506011840789780536677421177147917,4129908215306549972306515071502,479948568225676996370371088,4288379048182891887777912721937,30506011848043778176238361639555602,70452816175774495827795735522111001111,101210690076,479958604479581744309408303,70457359891139638563532955323616924210,696975387951878086046353748768250269405751,115168023184,571733533401487125740041675792066562626239,116242682647,85080734143412216007620653001469498138,3773381483992360453135567295259,195868859424670205243167516,30830530399284500837703066202313510,3723878398533908688737902826280,116242879273,3070244839271966393151471260477,3763492480676610742045980365630,3783299521305122734856098255680,115169989441,84567298882,379621450313938518376616771,696981374102783336583550534367036677165892,3733773447659456241663342318405,30506011840789780536677421714019143,4169528341487910098427834045256,295011403236850093464884041,25962752021863695313052498836362058,25962752060549764298616000473764772,253892933046530587658666959617190630309,102821303212,696982703330828645146361929322973008729008,28383378301564375340725064202994586674613868491823477340946378949974561791]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1120191707999621443174187963840117443427224250202900840120379869029934559070195882092740100281929686730157661668676852149798277363761691657053783666238930092692370362725759821263295756837174394895308391580583746033593248531867125335960742156167896361947723052575133926401920687473836166185033277889288454010969745861702400016973122926998813567972313711675025179524305163178399894591068601973636036221590246326475871674969463640375110836195330927749409237192845531335144132895775344162948313996529902328455296563892658525165693234890107119909114616030562010742212791949684025036504111094683371130590320783801754678110848203419586778854230506062775182571366419610793258195038335191088830545151474635834762948088333713687718048673177175457688948943468073667188766099277081021780927447687289009574877629508071056079610094917156539215121741284841138800688667749623427049732267144708481159700430530803513211162879205130789164189760187308594271601787058122897908429509456828057604355249844178586876624513820087367195485109637357435252629222750825559022818270155975003721756364496634398180277813947338127997176655507914857908459932150598898771589652309340329648243384599988406580114149795590203894904878193120617649124432980780128934863532289794757087238124752156563202770353562922934167827329583929995758657397507041937079579130568566206797539989454511151999774704665488117837137079576176324275787537164343928315011150640846881234146781807911183959810105785340209226067219701401863386056850812613311767053310177660436281897824283451601730480088141052471875316269635252379413421711227376934830862262221363030051589732577948546456811869011330667141897926795848537243180266068386657272487605111521475009597225401018462562490992786475159060784844170061918727668492032427730009791671408110364109863557016895393322538674285735435851970810426052573198460533052758985959118048668227008701740466520241018480146468343548068704113470262494779299164929363392264229576998282916424178112631340731767570741709927055052658573453082428554007854559038824425312381476265817478939854806926361587646310197216589734193261246544533697759693167144798572175054393540448084874885479212495010271952677601708325648858623433074446153419086922017449487978183363265984886288908828259892401680855826805326594295295763277027631325038067154387529479657938527327370001108553902766522751517174158832092774948948647788000865724792680700638501517783985990300644217335623440385156583435991894219965175810575867636027816041310865568431879679699474799330094378773914680814953013358111208802557971555161077878699166493426717827269267259817640380549867779486120121248850095916125338084768090718077027391983750986263821478803826971741003638926417371325449731399328952136055731092543651089194260460513021773871474650666794074410364497487902871170061441495114049189505345188424392942941293051270944870966486824990307287171545093129689566625612586698287991536152315611346448779978374868413482451858860320894417381931761524139519864449005000698758334)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30507002302834934255441881071326215,3763492480381300654491941311498,13827725273538252973794966821807831565746115596,374776154674522877107835919,67798417171261757632956485501488141332,3050424501787622185336264856597,1383073708244919693518825412262765475566617,114094019614,4209092854719988327434923938847,113020539936,110873252897,302259202175810550217937956,241814238730091270764696613,109799773222,4169663750920776907672069608489,25151356598887265412911167240442922,372366714822651027402134571,372367305118461386107786284,4080405121582948001594859328557,3080149569840360739476367479855,19229903306034513293341548658431026,571731539559820266956078559138598772413491,305895129976429694563030069,34831632655246777521207,3050424501049698372594478257209,374784861591768861665694779,3624823851101936661010415195196,297428516934256594264888382,696981374102783355927101626065837685216320,696981374102832873528673041276833650185281,2347400303698572666690706478147,252695751842387430690395205,301057360662648111433389129,489630011036498777707058251,5149859945552664878946520334322370382028654624297144653827790552110162,3723878399124258614864468776023,2377056458551455663814051927131,3783299521305122770042350179420,70456386216624325530816945786311742560,9317956058027188911068416241286539404453251273538647954532,32470161148251430589542,30992789678531565876407676504609895,454574999821002989960434794,379620269776376397172642923,30992789678531565930450872033055852,23909826915584906826863,28337117550869238256753,4576057476125529203,33649779844097590301813,35420667275173707650167,36601258895891119215737,26861378024972473799803,23909718829193849738374,2476109802223759500190170059911,37487062721259958670474,2545476756826886822871376991372,220050178208687569570337933,34684040540910610683023,232516856104539201322238162695388469516511019068460863047788102980559736935570,23909772878986988360851,32321614270791040504981,3783299521305050712447506158742,85080896432399606458278514808098428056,85080734133492973311210014730942715033,696981374102832873528673041276826939069595,25962752021863695313034906650055836,307094610216265481500693663,37191554706249824998561,436437274973455094019986594,470287197922664710911759524,459410703171527897864082598,25962752021863695313052498836493479,85080896402675740690495679971961869481,30507259758095331026126583596061866,374785156793719442012574892,3464762923568616599897167500823791976810493934394902034477350233838765,3464771153100419091149797267998219156556503038921218149142891980919983,422944693235273424446274515507537283063450336274729643838444672176,422940876217946954250691434624488526633449080984956429848504702129,3464731657977495047918645387406970505093611246649784429716662195066034,422943085953950169417295599931335421532075471448128866472246383797,3763492480381408751883483223223,32174472690159508329656,34535655966782998516921,33945288098829181195450,30108185121534821668027,31584104822205691008188,36159672105764133967039,360275537912893099765470400,340930363831955191593768129,340930363327552033328272578,442483380261475680100226243,336094069753274360757032132,355439244338615427194229957,423138205676134613663028422,308303831273901288814712008,253902021312832249476519113,454574999821002981101966538,374785746963422407639733451,10385851615283154797068074528675020,1198400920284492276967687263437,10385851615283154761030480879686862,1267801729533547841065361478863,1257819624170995367112986006736,3723878398533908715125376586961,3723878398533872686328894493906,35049271596843900279592537636476115,493256788495342665231176916,493257378863210619048629461,483583611051007752809288918,4090301396164705704361229620440,4129915477421837873158001595610,113023030491,105504937181,105506575582,475112864947218479671547104,475123491568991181428036834,106580186340,106580710629,484794307758040261008233703,108727866600,489630601404366731524510954,109799249132,109800101101,422941679686981057828743857693143540004610174035445269512915784942,422941679686981057828743857693143540004600502628888352479518135535,422941679686981057828743857693143540004583577667413747671072249072,422941679686981057828743857693143540064033713772782751966423160049,422941679686981057828743857693143540004577530676069563786032682226,422941679686981057828743857693143540004593249073970664704469898483,422941679686981057828743857693143540004595666925609893962819310836,422941679686981057828743857693143702382731664871844396739591410933,422941679686981057828743857693143540004577530676069563786032551158,422941679686981057828743857693143540004585995519052976929421661431,422941679686981057828743857693143540004577530676537957939563205880,422941679686981057828743857693143540004577530676087597976826156281,3464738239995748825733069682222235203761331476003958653805722336498938,3464771151894872231054413717632168013050862687621609830851569717089531,3464738239995748825733069860639089815431773993868151623938997518341373,422942885111214567159402288581983912371068472817068342593740608766,3464761278867528303818160787817072668947832791205530585656851566957823,3464767860885757588642329407693802898349852722149583415786663667045632,422941679686981057828743857693143540004577530676267741961920976129,422941679686981057828743857693143783512370079478526092528596555010,30255578934535570724099,34682797512225863111940,51628402230519513980098230146033897915965688636842954877834503,51628402230519513980071000245844987637672625336065203364959498,51628402230519513980098230145952639531786996275598576363771149,37339633152164432024847,28383351367950602608002159052282731773102486016594458166261673684320392467,3179184781248341367782288168213,295011403236843491831715094,19797969280834683930489893802906904,19797969280834683930549271726265626,3464738239995405510810397640717485098073860570950681212237278738650395,37487135036140255417632,3464723423825230713036510833532667066358793437734492539565818223269156,291385954105665107338073381,3070237586602510439716138194214,2505892906980809614469024879911,302264220284781501363098920,302264663006639271734514986,2476148492572930182314990343467,3464738239995405510812224607027025863724450938078171510629372127352108,34240327906621554660654,4090300178973663786233016554799,30831778316589461103425851427263794,3070293205897184004040505759027,1904759991037550829976170537425557124490285718831905127035368656447776725376963892,3773396000105323926129932506421,3464749760938326922644805201754447881913710189493960397225091621197111,286545674791597047582168377,232514647343480653354945404963230696303240049249955019690567186569180124288315,26861594155954623845693,2416739461273719753907621893440,3733773447659474267062068778305,696978715322273227600782983254887592301890,27156778182317086840132,232514868320688447168836445568815571148527745495430218000385645251901183497542,63810651965122397204138449283530167626,1049896470536797712518548264270,2476164203885642158507327034703,2525624985795799388758018594130,2179039251643550627919248627027,232514647343451029049825505057561766729458712069834788687557911957125303899479,222468326869541567297983833,422939871072415858524875498378174025256310009194108202887157126490,16949791514966022560184503365097500930675184987,2476109802223759500195002422620,383169562539996314090547665756871221550233069853807986,963764743854241134697293525028045867193715,3723878398533314149815147074932,264782796933714012697236855,308303831273901288814613880,2238410805652363463629657445753,4090423499148424518974465578362,2179001772729533281170834888059,696981374102783355927101626065837685740924,2228558066273847025726294824317,85080734133484513781951772922246632847,3763492480381300689674970961296,232514647343477357122889784882266464521558290141418568218767115842171583075732,2387033735443474937917381449111,443691420259010822885676440,1743228743095269751715900167577,3050424506805154587783772378522,2387020430027524740010880538011,2476148492572930182322506864029,2387020430027524740010880669086,28337567983399742739872,37192005138780329481634,82955769251,2337458098201018016701543388580,3109858921414632362678089487781,2337514919485481402737951380902,304674690433802034132424103,26043881727984345999176293940336045,27599608148458812937647,19148892559436573398894741836928432,317309547632615659758158690172641915485339541842367925,3050424501049698372588841571767,2832520458062155433599218324921,26043881727981984815934859117729215,22392978635996709780170508754621897,1125473186273193690495435806302118689965776031868655053,2416730997464618722024078579150,9612937585880030404177053209725538007038655396531092526549,117291216067217618419757989511375169434893341103593,28383135662045575820662261961316501584533250737674131768806868075523872234,422941679686939149269070386599978743110616677437130152032186144235,28383378327897068646154198040250834351586991705428325153513384837901456877,2337497992753065312660327667183,618735427528740226835340080152481718873680600147093658484227577332,287759176754973586400646645,3464731657977396962220642713313119341839492875360601871803597691557366,2069121502376488532258625379062502541661689,31878856388623303710204,422941478917826195811603171034308870631853161493535779859660543486,3464731657977495009007625795109011210838706260411465314397114170873343]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 72717695266135281623539133998548623674886010419342438431348546875178318191706867258391399103642579007133876490491537491128200032759917487907824993066361201212081175024266532123809851612998325185371955361035981860760162454414650120774455446637814440638300032828138201255730951318919156584316827303320428682047790325501140743334473740842101825140903431992300457596519458327970475488585008967996373556073669877212507381833536389190242132733434921025490911596861546558876849647133914454976290786778074429117376238663880131148140181844321989271734189102578030630213106703527142894212903755845103830613931383348444215837321300297483192932125937143366498906933833957144942444162568301303899931538778345407197094343166257939809298174782177712311965490246854876219019524909711165588244033725156114269141969889847201893569211865012178153405431114420991421775758783231649859688351081780968528238864618099774220228389856417936602278913780664177601794491110295641924669477611910076043788232112804367430151868008043513120265262632007401183381187240519810802971863387669333257958828057350492988567442358397970831818500095099199712583841882381840391034803613842738809502313221925984451837958437343350207796036549932366107793808534597775177413934397022949397949615551106361462172336895487575344370533053570334291327844950376107294975369724273214594508280286980032427735080750310896203037064717104946900668247825892284734400568976198125988589406017887421353609142242816286825226179219683783177014733164390666517856981423570694690446394483454942126004060368212503881776770259734444076083046587097266853134841832422105006663553071200332111430907844431832687327899471991515447696706147305010369259800768076584464328393292641841465643236035037646652318199244127319803779810649299901607969572960394530679653057677923061538490339205873481972818468084191428182225473055799865935233159300468867391185858519651556803067770542384838268827788750891725279289403190949948069808039487464636981394350765822309369318910385723303780081683976089841625068542575325836478509514525802073412775954531504461543408591841493251289591965073808398289845347503057066399180942905721694837540691548158856331796582171313961683872688845353359111053229484932218453603164237858801774566190497569559550728531553094464679067760891492367419998288984773961601845669521927350719076922974826595091423375254368179223416003854033464065368325935614739476710197366954473219326773866788408776016792388480888035915158793837128845254532470568111945860867045429300110748170306183841898034593086152626296193978056091722381211441925977626699792882894750242666234993365086330888158792875455213938222986886993870493891677583200360182319048404148135070149225008626568124089546543142337664007778955187188485228651442716628037224252814225669302824652915593343798753429216074169681786579776274978779189239774282735710137291421136712617468644109539592035552023429072865110734109576007389482713305786156298939329058410859458941295500156921325300333040192589176123257296971877542844947085652192376773918826448407667760224321508757743911615400388445485087782707672510886275490514341727277437676418291386996219088035658299659253229012850663717304315111539286705716107785379997118735863172239851241824209038473524519933935787743473888901329519726074876396372219658859123181131377134635372362032741218587605192998481577823248504716256387047937571233109305661416499732605813958992533707847924760642881574257533914018355516318038187802949623750673515742623007503094050862240796506513829241363490971964057913904781889793409250577433938669724384748347342195164244340007382489518395696374416079436848975809085348254973735949117703330512550241834144643031766165464692491646640961814423657748826276227488902098289718820013675621355868181603594807376331412333783018779650378059763171504)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [295011108088942715088803328,291384330431876630674150913,37045314008291889780231,1904761800730940054756679979029200474875494123855943650802996096991884551830902286,4090308651047951145610707408399,5397357526731373475494443725714463767805498896,3464749760938228821968602105423240184715704724750218364165784092284434,295012731672674566862411283,19554580314809042693171859540842009,2337507670653596706381431477788,85080409585200949090504828480282990117,307094757591989314265683495,29694556988227655855195027222861352,232513653397617277873612875170651982976902702282916104763645133881283653670441,28383014287977294386530574857049798832793302304558566376502821032998213164,2387033729982698209565729756717,34831632655242214118959,277154422952952319775224271699652515378,2179001774795568621825156585011,15603927253544184098773597751765867731095051556365328882384797753866788983602190489148,3464749760938228821968602105423240184715704724750218184021798997464640,5149560463522316121059260957367892708097729442364672389777623867397701,25151356650877569018342764038395468,14280529874316782128285604215363150,114321721037147482059984202967483029071,14317775396168736609713656906336584863557293669,3109856503562993133419739551334,1747811206639388179090441706963499981149828,308303683537808117436683909,10225193418219527299371861103900852836386578946086748231321,3783299521305176813237878625946,28042438110221288937116,1350394638698753890551278301098552587327135,1747775316915128980677936634074284507207347,227305653569578170133059252,227305653569584767202825909,25680714168521618855607,28383135662045374953406729587532058839271708092348816493432645226419459769,25714074064434744971474952225306577451899612429104711260411583,2228556849082877147605302122177,3464723428244751729385291200270383024916184727868172921351984066598594,15603927253544073509059198434027814962011552801571442449036537574264739735752395724487,1862070986719092325309359888073,14929656121781454110424799922886348,2476152119645536931389383808717,67797605706495997293460516603259197142,46773717464514481059191277380714149111103708403437,232514647343431282191791234088429304072403738058305669584726824325297225340656,209169109619915558012524273,232514978627255928138730425324572909427840593355520986464105187364175093176057,1904761801283079716420775673042259149814774937070354565976484617916910582380107516,85080734133492979066594167933251491589,85080734113695610434880810926969329416,2268172147088005049414071228172,461828554846816746537981710,123626479682905264308842688850356737808,3060338901991577922423774582545,3050424501049752422387882268434,3783414369405650217397357844243,2287990063768852693607158781717,301058541308287839143499543,696981374102704075780334360403826682369816,268414002169590742817281823,28383230044898184999459725429602198697301736348379886989452935851555428129,85080896432399606458692850378574894886,3892234614885201898028365322024,273244834714925284021344041,4050661917871631396599383660331,3050424501049698372587767830316,18243686561005654557808087485114705637470836529,3119751561396466806824578520883,422940876217955930793301895229894052160737985363539294443105687348,3464762924171218366494288854152027761438429910340728157145897547077429,3464771153100419091147968919047925916059829322851601894842242033784630,74445774203715787254945616538280204087,3783433726238289540885537298233,3464767864300500890784124069749379179777929259012666462457617712420667,23909772878988867475260,27599482034482358163261,422945094430283199623405913269424968081130112157017335658515273535,232513653208877904345524125639581700779934947728430560346695058380453410248512,232513653047111642123401140884726254490730038925417494991428297984582987552578,1383073708244919693518825412260563230988101,42187652673967430688329894578991903749140362885057409045187778789370959686,3723878399419406515649801623367,85080895838114635599865756829499791177,24989127097901136677734560738088778,374183153098463745821511475211967241250153042697918286,1842265156787323367406785075024,3109856504005751019983640270673,3050435381382074904257051629436,3050435381382074908655903446909,3464723423825353318668283152845802861408398194869245266998850210764670,3050464403865959064571037161343,3464772795590814987061151959640541880593015437083991122878545802827731,291376655703572692219434966,1904778083551332399306198009237979556064818194037509761802393170498907934609905663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 121880804177350868803700276124757863564957631577229915836208470254155353707167123462223483074382187558664613107942528436304154789382326413687215168948321855736431169969203289049477075992013100650343819701861099152277877697921370668835511278967819166876061612548312247601899884905145357284955982020073522806915286012359321645740359263859429207628320680633904017562775309746544272062897226695589598873074411535062976411863139584473985911814092888585807123499348524952308077858785569821758605343457129998645730693791272931498218854587309578002074910850668590462336187127446316733429048980774163984976922897610770795001419484215094960136908344875100612648140619309827248510524983129353603452268488545876531806298696252736502234052208067991468935396162381396917083666486182127123114251383802549575224593975888149435967583653528610925748710088810669097743927124282950988814300160686918957401837620863925052013965567905044758958466885783393183428669894079845416495919093633830918889571017274740811703386099274866143192174267665248140347295952989926868462919812399094144423958703774095841518028975470380590317283918941381667501457045914657245816919702504591793599323172490722233511650674984824891989317021069484168435157259578791588706642499994205292168499588218929041393614472344020921920022658039568172922894582032325479864767874972370762989132931317234548094280931037919822012975049679036219586633159444016238622504588459545538068550522760869388599174082740251681108811671655986505346118525424512511073730250319805952003543305961699304785094906470665547739667277059875980854742443207230828780192027562949585816135268162673338305585692859952781564315003884202983119278486377285387320978321325598534877970072983486475155385394316442880841456687268340886575293537482558336913976487192943595055590346010726110161552458662578305338450045042593054662523896669978513966765042961665135446268043784180422252935906926711994364807612577451282444459996911719324554176423197162414569920451876398549353829064128687234117778340381100476820486300133760298434424315175558466563849557057230522282767684932294947234154666548882483012271536952369942695831849780431549102771151407864259291934287222053315739099700957408707846891470223594610444467991948827857896474524518427374021377580748319473744165679238027491851255255045053500978784991262501782198108653657376855131291055304573810909665327044213998046371685417606733758529905217802119052846974283572954474358439740735955712602626909266919754407938888732601830731861149950452495186278743283912330662080993393723570440413567257094034192740304654256040397013440546373973667635189504404829149989226272511089491827287846486802605217620786183584759523127712925550896201065532223435611386814074041285250817154975131986498681249375194255329453362793389433606800443598920938030385298095644362292844265474475362366158951989365175231763157882989464729083229469751237875252822702256131138005721855076967765142130311177326354226810333013141576016411245037631516399375287167771688328326538371078087470230085076938320161226834730417317812506858349175690442516025845974754735176130413140218624863048977468970571487142976292578670242593396538)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25680299837352141428786,5709649609331364317484795047654022818803423285,3070233959825051595825124317238,51628402230519513980081896592340543414592804850989009214904377,3464723423825230713034683644248346739700663800079292586961840616249403,44214974365898902536844484252674918008472383723581,74445287386268799915788224592718534718,44214974365894249751705042562472903095274088568897,4120019202840080170391631829058,3050387024349290319090063022147,3050387024349290319090063153221,696982702843496172789538371354309520529479,302264220284781517201021000,1904761801283079762500929810662409834477787764029697304035050319949059425576425545,422944692891994428407571141893427762694677993651122649265081686091,9612739953589613098244354212054445662562866041273566042193,285334240503053958726719571,3783451845220452324605416937559,2377054044537694143155753457752,3351078359224916058,16950254236503935526321295522338564486288054364,2337443590648406740186889230429,3070166259093691409269766527070,28383014330761417213159593822001200409244497398950602637344894031387433056,74445774203715786664649797383481399394,284125314881608709078587491,1904751848853974857176917966822750793665950084127126227487480650470570403009140837,550804898609266247932789832295062168526313796029454443,291385954159734693022898284,3723878398533872664338930374766,1677080336669519868840031671797230179326067,28383405287843735796793992707265921371217665342572747989233771120864532597,459410703171492704633395319,264782501767774641478080633,28383405281260110629464909548370502678895922160039282323705668874634795131,2476171464524974367268951988352,3070196483124643542324197759106,6302382007719140482425823792533767785832287004656565655777,11329769548186845591846812948047777071921043687,3464771150086723574434010061372145871168784003958580080449500635994530,1248238596091295458359040050037803157449192474440964521,51024917722545610022793105021034694252306217462002896801405377,28383405261510439521751437801347604219909240940278869758750699147482110450,3464771151694004954565567509475805489304016171226634815666965643008501,35340365590588436059590549465509773725603812871988811824943441667963886078,310731423478434249487948287]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1821761864111589407711644151320448281411755975666450977547974646088653284555970335091652237350409725773674863714181505397744812129351169262098930741695606525760729769772322139121878803591664885238905815391059712848684168611719452306560263902270483553240994699629888842435456839452734308157548159194258178443382334559710725989736084219454753149955743197787201010872920342212512775533252595416537378124345734816398658844195486307002523724109672424252688260774109289171034814037213951109984676604459955642447487061962230420914878092297579189230287523738321049984598879691005048815001645945419898268732483301298071866238659200960196029252373380554593570572174549109996713260625273290770728573735002642976789145284589817123401613090747078470261549656694126201097994573043736624612375653472393350378371215347928759853242437148449719363142323801218188497813541953503268013959593171750375978099605570781509561284936632041346877438887531602866642019696931414021447823119270541652755548672867597674438510045864763083284347613120395214812872807497634211683289519199996289603460108462806685934072982391640376958250754013560517576736758652798080138926315547816533996109373020710366547043961966145804963724839747904828928832985854757215208618175706829042793261691408641019173040685916123524461570990242347666404882372475251669974404678458493263381863996446940489528736212214318124427622683317465206125758309978298325365392847601972188155611877325730891170081082306725650661191122540026257391578780972418267873977470558511047533538526867492191647409838283402653193506229163269924362588500703610902090335344672035437843374111802026369738479867678086762213619868676209931116104359173783420472309726609073718075329004521227242791999176222143167865378320469265221301386453055448103321958103754736596637712475288385996226229086397574555319524629842164878048026894511027133910859967250562775571715854355270646330735561508144711957294793125689459163627134773257284986246138924554860698969596868344026585186500516521823474887663774696281028195722135947995090576452312342263728914407158073467711712130787074375851318733580977189880331943625515720356860840891792144798014938728127767545074320101961824886345850415109334909951077051382094283596279536237249744753980717815232420717155205570744213613732848105960546694745789989122005637898144505326959602049829950035848156546884891196023304522170826098091939712150421320516339526632762315326530581341413001494069624790448264823570618830400780359930007279158247268684834541787713275244999570944734713506358416666364327741790956934071982746581238257000845433618598795325204618464195412285579418285778696236874166381801186341664771595488208811845337166078216344710518365400293216195608691105237811110507083605196980674699653509223824680861352526348097473772706827878012129446838173065585960874944180117498195364720356990823381911114794386558026461524504216984737663437482023067953612040881557006902433361300808187727760599750980594640599822517885823628911579237386484895162865181788909)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [422945697032070748832008998981112188709892758551011264572964477725,226094366260204621716724511,51628623008665775501691001094845745717680856292551969488509732,36601078573765005843238,2268149173217337386396398394151,30506011848043778176196577780865834,25475914764209097524518883861437228,247857539806734889492552494,2386996253282290156061313080112,1862054061462415769924861598514,19148456740462739556785849406528309,3060255481682175350000681491254,232137076789023220387846969,23319422840687685049147,422945094430283199623405913269424968081114395531066535120538442557,29518339688731844582208,3464749760938228821968602105423240184715704724751990116287988664376129,3464772798805745573205992675304472918418658769555488429844572887325507,3464723423825230713034683644248340757769034575884831111351124328979268,442483380261466868974721861,308303831273890294772243270,454574999820961199659195207,302264220284781502705277768,272041074776381591135361865,272040630973543352835119946,459410703171527889005484877,291384329711228145885453136,302264662988605082016062289,454574999820965605759785810,2337507670653596717376547756883,2387033729835088219379450682196,3464723429248891832652152522430904545494825945046195187878309674621781,28383014287977294386530578145919153672188323762615159253091063760455736150,3050430545678742395942117088087,3464738239995846956331326461244702338066007723893598507698255520078680,8600633083084024112648552952437593,7789386226204146541703005213367130,1904766324853439134204855304684292253734676622926357311671964578096475249344519003,13955288212542417243650415401245532,10385792185693475230774514389130077,15091123008167146522075523541244766,9087618921352024811390322480585567,232513653424557477682729243996917598463192831484510301254346329847218270640992,85080409565416877166995646704291879777,696982703574088775940027309298253978147682,1904776276067391785773827933838291023785384431214300295625491890144084162986122083,232514868320688441945870933005504716582814651961875301422469411024352639720292,696982703574227477208680237173667198180207,85080896343200216404954926920842091376,59819560017913150879960194246011722611,14317775398827192630992840816747663542198672244,46773628239745643809881306854939173011306607483765,1248192555934793988723529972610682611881254232887860086,2476109802076023411418449386359,211586961295173613380836216,220047670568390653122059136,2169128477774349893546155842433,305886274782577213576649603,284125167091472341098666886,1904778085208317737365107348366553408846559183861502852140379007143132864252746632,18256347677705395673207877080128395,305886274782577214113618828,3109858921414614328486222699406,461847149182795861154798481,1236237474771948237645946701200454775748410263541095327,696982698705854903083654755735878830332832,3070244840157428127491186432929,2228535090779487476296339364770,3109858921414632362679431142307,253902993706008952314042989545632242597,422945496802375270018330810754420581586064680324846161114768350119,2228552021201900888468440914857,139587233524107021005598545941421172349540815575979,139587679539010991618061380283449617961382667721644,10385851542738602978499239236574148,374784418923954293264587718,1862074615858022673997233527752,232516745595694774202186627822410110499450812197001288642117653239106664405965,305894244640800547561446351,25962752021863695295038106232691664,299839283726515924628970450,3464723423825230713034683644259237105400296361557453613468818525658069,379621450422038109479050201,232141209256012496925924314,80390975988276670066457851955124010836098901416930,290170534041230249865812964,17201266186720526109506817352965093,2505892903733876423708277283815,1822460533715320677875035839464,299841940598147285410946025,232514868320688447168836445568815571148529739661991966634193142956643589561323,232513653047101767689790232562070393713559220439874697917323574042827194375149,28383135662045174086154190369100847999133394253841316318746456358141565935,374785747035486605189782513,461828554846755158048349171,3080149569840360739476366957556,10385851542738602906435041685707768,28383014329115912704884235418015170944227895588777399201228133922673794043,308311653576219420471172093,2505855422014891020492617423870,3464769506390314918827837622424052985306175471226715746665149658045439]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 514280649323727783046845698091117885643453470188014564652987844788206309901732005173240068413780803117302659421903606565529149622532079941833985907434450233360382235862532946789749325854957841223986470424411158056671608403675002264398639186644579170333752521930050685862508520457571915190674970289398287739723809675644668919122955777255273693627389528277098130113010507192713739947186712303631022323102716880207619618313708005062224019474229589229002134344348961017760670105001497222998980124074804817791408656711051544363604445821848090712165802333099705715016487891835587627965726025368487198980121892414787225542508516572934987932537150507028548841348920431094168330216631933426680676687340738778969413850547508492327312912140261783602165771446805464049317747407494596011631952245655047014303834444368511828374813468802668843552861620533234657290331339886467162998802319822848238718684153211368274498174208383201448521230575790930678346577909992979631922345833539230637203663956482538494125028305808901637532170274844199396625253130687498524285469694601994257183845019145796540946159144552392517016755729189788927259375960111996755004534474687615620568021506952293904907794701237524092652805319443880148271049058056224137121222458015636461913918634413489356310750237720862951642107508015809378409865502067888646181209344262402929632437146278919135971450705887396823357139798007604447973921928200696212231897028070228425793145739261222872360046941187938588252794253914471904055808472766832848748286909345473525219502041906303561272716863629732128337410480395341227330637011267751124840027251789081646477435043953501894437169422289697899296798658833691666289454718425978948318364362853544244240429763261783355165928347691986361340646458443189253648798592368906093851263911311281052878086423314689572776392457844213613365430621120904923790207510899841775892295161000502908340411048326378568899619997970714162437025858688881901241933572458555747276446023708696221766408692541666500702374082349656758075349074417618194048126215355211434981977147598888920684960397258509554108331309384654521327297243155917779375110103233675269364957963760183751875450044415512175235354035843651432641247435468636786985673454987705279725265940970919316795265325710590858340917822299300317065621428995008865017765701503572504803387306973703158961443427381830124914637649913327781076611863798451933356545436824692163866858906580012942629538425705661627390499745349991358981775689921671809368467416575815751472433166427663136049592116240418924516880042491683792132368630503455861817556408225085579359377725778887320577196742159012789760411396613360101832225222618492493719878013693055752011564995228989881942754627045781623202632681164459342062843591964595725066088973537831689466165535019890811804078556046887635351030837235772502552272701586538612728760815633159276468958810435259691118665187800947103203152901538577565713409506787904233484758537891875949424702358648399046045631458648645028668624578099528273378052495616975672308114236990456775658687445023043895791402744336636986263827675042649329470827474353535415844027735354280274707051771370313026286832704477329136487917252911708327785588575794760505518101088256942256260998141470468)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3464723423825230713036145458139667894971752965044332711614633955564546,13828062750559752122444583633703137888890035207,229721881895328943919569928,15578693226677946410740961642945546,232139142337788194218974219,10385792183276066169276841876659214,379621450331966117467986959,2387025266911683102404143881232,2525681805457057358504417729555,2337458098201018027696659274773,383169560621908991149091840032848311675872798493056023,25962752096817538851017276697386008,3050424501787622185336264334362,1197934844983480790348695737090046016691230,3464769506992916676441107965053430872921764550223965144651695270403104,28383135662042361944576738963084959106238259175356773591505908702597356578,3464723423825230713035414707304668889900475784524823798845420344712227,220050179631829449866517542,32322569069099636366375,23319278795876943830057,2387033729982662174168150744107,15603912432156540718132841646929787370898999202921374170661796114466177233581117807664,302266286590349131931688007,3464723423825353318668283152845806184640845009230572551068348509854840,2515714207646575493793103355196,22433835009961551175014,23319422911065019686281,51629088887299602622025841001041050558107513974260570743119290,116070898748993955215154620,150905753736704127701821282953430936052896224910787,1904761800288783396779702897619561821710670170094143425876104015241553580706241990,3060342538362514732696790080967,3464723423825353318668283242048788972605331255165106636601643303706056,28383135662039951439412674372016695473315178540139183028065728994116640201,1733325224109188338012046007754,227305653569578170133159371,1822452069906255648387078725069,18498547963760391418614599689313743,1904773560423143127701559273933188045401724633505573287743668670146917775030099411,154868611426354835881235007183481544149,156867727846904409282862984399556025814,74445774203719413442108641271005519319,1852167466109120750239638461918,422939871072415858524741655792033783818213914165270948985757343199,3464723423825353318668283242048783653340162666678737010278730016595425,37930991895585996774882,5709682307679989937800093604615327448560541163,173989768152824482193157657183471845795651213368401521302683441715241594955853579033403623002563940403663586280555328708461043199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2567691084276717263943417869592784069386824344312682294815631071837855340222739382039394332302465819195271600509182253153500530455892644808784727616854994309869176207084026189227004813070859937213159814824334085385551681887159103381575419489567640590532215884251220561474168529062561578595971800281175913450113376139047319740062595471157614434881781044322663007630950570273362994604491111955833522304844778175336352581595585787970896145747610312318301991230376273767803903036409891760157440180777076720716231686289502451121058464918862032476484843826188998047933742004829836021704622456134221631605949909624256944526648536659363477084731787182517877659884238687711506704227800316888341335173772248547142154470329388758051156106625148960138766094763345059037633558129098124731694205988875327081623466422908414823567626420045329210154412147555914473470531959914971792057710174231346731969606992569582330361078005639079322252216681529213947364432662085403145329947366304488906323104843169181735007783261891855224674652897005660523869870120951161811949462141997460278909660086035036140015675970616096549150733262843683217263658177637770961369981211356997064427758615390105857083538755688452468618753146827419115366360301126047366283572662465960212720574787429165158560867014381167918920331305013990933593036915959278828677396959422761914616703256968397910630548816575524230296658143736561889365942969854962522582489487805254716052523029817821203312133361709410486560700260933080245882783823889950192176944955112054314043726737775694863864434177962249566319057456834501318601866872126054966526990558074804059742152549924153227047878041842688558557683710190189583428641928837947993060042457951714529943544321539311374453994774562550267792786101408620623455835084338236783305675152697400507580380649229904392298795881311885945730859423101580011693751521681992708119667392370014960035533135067190251757848912894889946987381737218635611316935608865324055416336238463317146606444933360433457244718780330654183409967681681135292270577725476476212578787233334340999964658084699980706408048721982326744788307012700704586330610257606708671746927291293682204218625538249475819206553424530906047571688809589038095876291828143866668392940011322750107673759535511510530454146434469057486220989902933751688420413197442706228547679283968430500989552627115978602246004559671485593533673078880955653990469560514652732577586186621298968516227163851715845292615207648941119715506170995685948705685106079380831368025542663711606806183246459449111432789544181054790941576851576664216019488132729413720041001649409459231748006499077776693222975368575647698519505008601436620398480841628205586875150817431478691427273345853294377080806160871740226408461793318021017064412165311747345029676994495195863992870835523297419573263667869120743550950034034296853486831118651527268160459801815510187631500731509190100421204836882598894058370873660259196821614611358225318612815969367913827219359312505745048931313314219303255392016488173691051584322805694596)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3842681952546502449131768651355,2525699947904559663630645042781,35049271596843900369657933114121916,66504034169972064027454395122262738539460646870718,51628770128227102294124954131759244731708502876498385274412737,1862070986719092325310701674178,232513653047111642123401140882899243639591896023924681179781683447769190375111,51629088887299602622025841000716413127144104854070229967576776,2228539928253725423486414692042,28383418767816667735703491996317260495353164958000292001657922357527060171,2179001770811017847712174939852,265991427082939928335195854,15603912432156540839454248560373306499373177628943945963789754819578331646480889421519,291384329783294536016404180,1862055270388235384555915583189,2337458099824367543776212197078,422945295518280956740406557192026049921500089523426930031460622040,291385953727318742602653402,4327494382962568123466049393090898094851574125312973730793640347049694,1383067061293505664172038543856636641681127,3050464403866049143161459744497,3723878398533872686337485446899,232513653047101767689667596988512112358398689931734072821140764866496327458548,3109815400085126236027799543541,374793864827864733374979831,1109328481019049873395005071113,3783299521305104727055732285195,1904751845761857680913756954529891224261775796692174456401510746787122864327892748,5298052459966173135510593206227907595234712948824310637152304439107341,5244132566631871855921259176053868333887438659979229492190097218608910,5405892246634775694689261266575986117929261526514472927076718880104207,127825732570981483495796711190600972919728965164926482729979837671064884026444098805374736,5500252059969802933970595819380554825287516474186218201150201898737425,5338492379966899095202593728858437041245693607650974766263580237242130,5459812139969076974278595296750025379277060757552407342428546483363603,5244132566631871855921259176053868333887963602172082762579717601369876,5298052459966173135510593206227907595235237891017163907541924821868309,5351972353300474415099927236401946856581987237669391782114511659605782,1047148401221480312797566658073400558516250936729069513258444050304945869974679571381795102488,290413231804744997625675290968685655694748908808383213908262858240205741301529,2379065194944471020549531983615472891629789022546763652481707512466612128432987930,25317308753662293813100151730248510648158452189857512644051260401189179113310896987931,15603727120481138122045496971508913814887961783794065024664232892520455091913417236252,43401645752042890326102779545419019028807537712119506755519168570595385117,1904751845761857680913756954529891224440203536352226900149116575669968545561845534,5513732033303378253867929326924064640624285484060643583496891582848799,3031252380973730311478922072450218416757221297196310470185546980994320608037904161,1047148401221480312797566658073402366468688257486337462605196405871460024631254448276617961250,1904751845761857680913756954529894513086431130410431488954768509218581297838104357,8578239702806366722437666062937318768129821581839482121846152414680329354408430028040972231909158,28383014287976290001180126585511732468952210494508398830291089373764263719,1904751845761857680913756954529891224440268878542855239054441053846932435264282408,12549970984436568214383550090404192076461047506489091722141385536073873672960035961025568748805932,15603727120481138122045496971508907823825456835080290315807025859129710570678012550957,2387033736918908172859996249902,1862070986719092312114951921455,302264220284781502168407856,15603727120481138122045496971508913810137635327770645264054117049331820591924411309876,56377825827973983313717,232514647343431280986416022476012554448766776851619012193494674703067084496694,2337458097758224101335254605624,2337458097758224101338476224313,2337458099824367543779434045243,15603727120481138122045496971508895851204043820323584391220875038413321868257167351613,1307904922539311048867837928670011380269867757306423766267390385916611204283515580166575431490,232514647343477357122889769915758635202230123757809300909045673872017200947043,127827493359227002451693628815375181830931267532299676951620759954730575510427285303009124,1904751845761857680913756954529894513086561814792093547485061315465889522125053857,1904751847197555732300673715178728791591706935576302118669896631370278466967838714,3464769506792049343085233494377436119951105534957305109506978733105149,2228553225847157128277437030399]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12542682471270023731256239890399947064391277545643916144551238293333976039100718017137914016683657049202474915911459215523377510479752004925079301927927083014571847030029591428837944343393327215618862827478926754496283657982361603524238044679913452311984760378374232803247654913408881474846839153606591551402243969448422158261326034390069126185949782077523403323780461257367826985908193474451337960459678982534287497857120030834702809754936928054971485619631779017490242881189478860096964564617314531397670327955577268808047176956005427961626307218627324506517139703896307435258889654775880370960607489674246916785602556557787874498879112131084506322320151654072524122085139075405066901419237075102551571771388441758098159190385696290185738190039356292140139856310431117799969253663180476406593784502134747080609558102526910906761388407166060926206702649518883399347927413794086004533062876280592840949888159617718691405535011737219109299581199802151259271849113650727395313709349242178712683017012622236125209142770645653050117562705361704731459644470927383699050288700663092374029091132525540067514525843882776482675510923726920836725931495248941159780737180166632932149609725107475170666451715588776511744507958974499104638138786312369784302036831427982986188567415366695072125706967728686258827666882023259774550511577146549265490521921109012641744043248961253300819844789671046915130670972236608104902643538480084539797264865569899114859100139486340676888718982747832919379478066002396727561265423306661810542545432175216517684636077169408896848973039069190256650838533194165224879252754337618326301849087073425096107701424935679776839233547315624709484912989305836883367328008572123993358024909967502786205629972404023857762503188449656037969947424290495361848648974553919559137345361932634556229704026938995783660404196095957186093866210326679982130895247678415633689251155699089256551507417227789828798307928496322739090153412008736711822977375016207581912908504302745452209506046888988308397491431764543412652639734637336700911483203979562831548836604693189191983141316204046349924411092912704320483178056157825239181206225078336699894565889566353235830133827322825011699993238567881073004194662343409837546548562285699783979804666126918989878936085333740366049510745878746462111645796529268568657459200350779967643975778584327030025214779635634814960493365916727048376609528254391133137025602597393252635944015214745775875472877008137891832182873885328101346323028789957082075329442069858357023718990123732609145121670261316313837751905247131036355571221261557440195832966618816484967113979371486337917042732115059582489428431416430174366080331616042269366566306910348534094100690006971800504319072064578950708790026928006384939741009957293604583227521668607381165960835420588694659826219805294070108682394500080356228482733818136857695396080909983159562199656035611296461389697604444689111698963284500464636079444651444081811002944214741453487759429232089137663803942318883852169020170525050584249035441854595024165743144123493222142596101545049960354491897316056962485491041043928586938942331976388331926874561043863106891879650820834582174568371208772)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70273774194610692253486985947015142568947421715650468255658745107725934883645712184754546025996492802,28337477783843713490961,84764543825044518436156898966870765219621426548926608855000246214246428690585487061839761877726535704,28383014287976290001180126585511732461637156072390757100066608561107640348,232516855902262254770346096511957842869256810101332790075365959997937329119264,222464932326323257011380257,4040782583748739252703300100131,159656362614661993269999747152100998568097629475777455221281966834180051248832031471378474,213351479115639299944514897552012353584,15603727120481138122045496971508868891247288024449967483280961892037769826509007233093,1254941987154614410624858340771367548229664116769841187821575256273927123748453104409425158227,1715108210177338258720696478599544577171545,1682441102953482770619957652218176937107553,3549170796561997922,51629088920236369119331853876715074284767029902465195574567011,3070215825937757376390993780837,31879288760580645822567,26861305789239030292584,167496926869135302456744666678334070890,45939749326537067706881581883527125617629666189423958963029536263687577721,28383216541879952744206496119475971977413928899082154635598632954381672581,15603949479291501613415919380609264453754145598039242922562021274881508549645936369819,268409573870074366037434524,276870284008211258962714783,302264663042668083249225908,36601619005720290304182,15603727120481138122045496971508907827115352040529048044528468751299811072868717109443,1822452069906183584194627412164,232513653047105059100786526565470810795635245590364880222222969604929051959494,301057360662522765765615815,631603954388920033909855359428586725712072,1904761801283079750977174870329644184061120485554194767676207185430371661841178829,2495882988649191267331517325535,1822452069758609631605758140640,2337507670653596706383847399649,2228560484125450226187356774627,207399393310001510916916442974195799229717330234659759771808014425701932528325114955243764,153191160541334766921979777926192327658767609797748858570797440944347547353958977022140674,127825732570981483495796711190600972919728965075848727175706568339339249488636318270562578,355546282000735357551433970036072603883991349181151160885124143527843052036371,304685907621590061551493397,15578604076861231037670026576208152,28383135662039951439412674372016695472650564542246725091613825463976468762,1901701995003986619152696615195,18421450109367996951436727599666511014476194077,9220421119245622115292469123201756593450967826067097198879,15603727120481138122045496971508913814887560185234315997639052459421148041289683640621,30992789678531565876407684022772014,1904751845761857680913756954529891224440236214759025416208477635070297002837221680,3815255393272887946803907376441827908184670005584579150691605875401009,127826400674701225061620803220414829720310099119265532491501190028051497167572445649183026,232514647343431282191668628454829572467492972993996493770056540890583031619897,226094661426368320423239995,232513653047101767689667596988512781484239700216625689342993884851362728255809,232516303762554510721725027773526638529255640995201967417263073303126344999235,1904751845761857680913756954529896705918891624174597647097805904702363469802053956,127825732570981483495796711190601021971558893037472187747648664647527528015376430928175455,10385851615274890025139938101010885,127825732570981483495796711190601021971558893037472187747648664647527380387371848556552656,422942885160254414966368791269649834171424512220711004492046541304,15603727120481138122045496971508907823825456835080290315807025859129638504285734117883,232514205631665086792117210500959248966882305094945217507595346225514614628861,3464723423825230713034683778080041849466142838346596715778264089764350,2387033727768998828933336572415]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1333198780672995400656849098356106003179384729916550175740270798661857068624126271241465886332941906138900908627720000793767993477102768972436463125565040631178088102947238777585157221722650089892683030887784481990837722238752218208450640264033775631000611768974867153827725648985368383061501117858256245286645167277222742368325028597049018508795399066027625525543561225222708156579543056447635828831927239995383015060897349573455294828720359010070371176406833616927614014622682748290087335093790597749660335112219210203482295662760004792216139384329997033348469212456069046778866044703750146203036022180761254679384780478837627143080776501431145342582687134431524721810606457327988253492643499429070704536980956356156455292623881086459687562665822070661292568205498193322197761948343597700574397980440330417116119701323171617292718848526481099265872948884157742038208288251792531127220175193127210338124886142114129488067323834568146034947949089054359868887114166841687277095857090524220624585354734519476006393847214523948076094626476977175466470407115399451284703810592152119860247658031548433523503210273624601420085544988896466365964067460561765348240729404725464447711939574570152772319621423721006457614254717947637674165032597632550856836710607517642228652986599200649429130300323358928914539762341269570581801682657909001319548677755306433170584514403842385720516356178992636273158626102309029397707484648079511893220443923955152029325340384360258187760151705231122237528118017052851653151785583219309357141484782514198533014084181331728286937891606018626222635059001753254310422437069616380958048024065996305049967554113854200146035139152432581907909856051284887963226967927651551354277305045950520522601680778950086897686158040511454102579188051438838842791991363469919197688537215305824080877957090136926607655361722528843058239694961689375164160213061450803141280621659793672867176487428113158759462739008025407457670611266084873645303484288047316211017505982786152151228082222934774371741431686690057327665446960759711594464340843522764909322422670151160297980122421285446115122079504430257357582546021691029414657820971260214252508254148211426612154502619250295818557060626384000951697154239840528596168371273704709539445942520779317087014875007782363413645459213729315427197618726355108998482329612498479562807453866567258468607843359166444929545780198356549493600975394600506391443706360699596245540161828719130775134412533235085709993344410574411312211948322289653038744202860343729528649985289273248459558008486797117772307057185093081351942105977525087285441033818250274240338900625144524991996332341468740383426779574054456148138302743803902714733630149687010358511797871664780886570797366861912274438853728741862778543353013338799564720497684904195947198265602475351179201762223438462044930820690651303921341158867470159403861167750242418116659334051723009567857585493796213240814642160326306973575138012915548450472473030818077885970460168435146886683837702734858029231629345605439060404423187066414028459663771607889553489424302)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3090491791218541725231952115508851397480279808332215898932038623192025270765953536,3783299521305122723869572932098,139218781199998666204364634943507388860629688001033,28383014287976290001180126585511732468952453883423642650336176740779696650,104453772079373255957001364894956824387690703131697357260304845966813914206424256252918055630057447954,1254941987154614410624858340771367548082529579071154025233937041502863324625243183699156214296,127825732570981483495796711190600972892789470814944469302597141251106385726979469010477596,1254941987154614410624858340771367548180597319968853203557386240688851528044042486675180560927,3763492480381156550302202995232,3464723423825230713036511011976745597503471489436701753257777190674979,232514868199314379489709826369575417689290792247820242415926019252561563099684,2387020429880185005392179798579,8578239702806366722437666062937322061750602948851660844274490129223879755424837117696386054169140,127825732570981483495796711190601021971562548709685496412831130785296084011124512523231824,842214295998499772925788506854122631089102038008781071779430655413780268371123893724928264785251409273433,187012236982919295854589006037814766777142459219853828928474768324771221758016829478085210,127621060551251219106230079621185938012,374793864665728548914569835,1904759991037389063714149404316934750210946648822551361022596139111394485770396270,127825732570981483495796711190601021932647508605053568529071221677461913106036169916949103,16530282385046878003828,15603727120481138122045496971508907827481129048412882575673717670542847737504970515070,4165522410171244208763566965683083614404829715055176224441895599612619,1259016059107283382797395232148186304551779029468481449330299067887970548499438307915265417940,2248670961509706490331322045985120718824156,232514205631702935003922688346557079279344684643257787565208031918362132227009,15603942060452514947716507423751853250846325071948225249922390484507563589164822635465,28383324399773800341948759807695731767209972702921763938234627051775861740,28383324399773800341936786455219666127555374825479447688928573792386819067,679655453294542655237580103587228322612309611120186709572151616511]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21893490155917671132548605245824361824782144498045096413935343605941023550251352996011160079105273189265336566398367665860515441054073576295365582779871605024939244379110682118703337644086437312506205779481291036341656525567284161217460826190757014371987998115764619704316305537450182661026229078724070227617853165618239240218872571988475840884578573617716932571108452596162067288073493665940356989453928816642298781643352097042077701495713305575727412744452146861073475266997033878512056207460605960047237895195701920112614238126262655109723182486612025528340858902819604918403658923343767569060069084553176924005315550061906797381054431029685771924773493655450052197748555054696688115125501887687802676662101643666186864658276533021270965721879128342920366580044199271078870829420142927898237025861555521327618514005474264862113217043912997313345125210304729543965828480418783942980855500187072496537477666768218667013948652135072500426102971699616605515429489293508040375064725184983188168600302171613157303507073622169321185891943578121227485361755925367243638768587751473696002563468504797652472400196306424956104350803785071419269658445715361762824404643557890498095265520258829856508953008802623869746370556395922429998560545029467322944169287659578202607240685480419778587323670309749560411055531490494358837923960745818398707753770350465657012621786582631875862225233052609211234124551760942780043172384937189100398340543848328266713425982749693336152602711386948424301434742703842157867718536878671024655306777490604571846038506498316722096033349343752931878635110748468709853071135852800689194281795783019170653166933167515554328225398236720258943493094345977832723929504968757136558653112717659978142732593393060464718183229949444354586071253656791414891534244795769789615694658758445814785337710878787537720532187885474972306825966389293978410895438071992238311874443877213195646618369521609095495769688571233531239665971016736511667270165245614768560596010513844660400200981944242303141108965429351385688276961887517325396619414239496918626488366818363274847403074108680231521967025566171897186099731296411218894869929009981226475726968795972985673996108867528542889938297741156780952006015229567017967366384124103793205830217713170996351105337883171922280678909053764350686236270667203302694830551717258803777833522433034517610631265384202667289592459993455407049606038981092429981439570794825056422354718423037704146581797107402405038383661701346505304820393712377873811230796251625827398310317905002517651106181401092708461240844380324812930475288153263145574164253099762889466381764926556712812354035047042140940808612606980147377420656576091866573224232903432868351034408196726582087118607503415767380308922484391534121871699255571225943860688667819414459080197090906478459377289927796862342918388604062915677006285900796788391999205920527623019169883214235326308228448569792011470159760823632951737293634670)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [575683851460319280726718916161329666862647835340824637564575425028209355231478138769357527346635608957963,37767286466706346469542761172694900698869207614790518577898533,1904751845761857680913756954529896705918940647432310200483634784221529476105708683,377257298732732144193353529725201586606479468790553697390733775459734255772840,422942081421414292498333875052374928521252327236280087678341620906,153191160541334766921979777926192327658764321285260400824876091622927146603308920590247083,51629088887304352725354618420831443949171024620558067583689900,51629088935202145885600299759120806971781768023741944814642349,51629088899284281646556029641347048522946396532677746638464174,51629088917243213766078164700233927747364082278209845726553263,422945496164836168545697332062745443736627915370102714920418419888,51628623008665775501691001094683367563548432468019396390167729,36750166096499361031346,272040041650622666780878003,227303882646116099047171252,27452034081501942359221,308310767249662008489845942,285334092911086967051560119,291385805793076000358278328,232515420514335831209342642139625644136948443129113502483784168581566853031097,28383014334052426450407639505908939222574034636286428479810999061979604154,28383014287977294386530576318908302534045422269801347606476526946658559163,85080896402689043596968004551437165757,85080896432383883781741606107673011390,232516303762590713830707701461217407601115163142014788386451747358271583036608,26043881727983312981501561618965697,8276074915343749669611879468180674,1904751845761857680913756954529895974989666997134893560121894874560052120613233859,85080895838114635157125884663571358916,1687995941230438491508758184188582866756805,1904751845761857680913756954529895975034317510792588205034667508383438488977220807,22828642209829015607249634526100435397600397853986063101620455117327040534852179010760,28383176101959952018246805580990365464959402979234082240248894547211592905,10385851610446122830546123783021801,10385851615281235813185485682812139,25557103904743619926763001089074413,15603727120481138122045496971508913814887560185238303681626407207187487467052896298222,18700092839518404165280734610130899370946252404033164046905582124947480275998380074224,760308233443901561984200600576387386350048853776803061,46773717464514481059191273753346394406285044622605,2268149173217337386396398953742,232514647343477362345830762550415635546209483089823401135071752971339550696719,2079890242497492868238740423608431816189200,2074487599690190072067680863063600571065617,1904751845761938564046977526915900664536512578308081086525111119551825803646084374,297428074212398826846364952,5149968548853448087524768800466336656951495453456585930833270789055792,626962950462492773579693691499985039325782430664754841797974500812,4468072241212073422,1267801731894731082500184090073,422939871072415858524920099866577244330643876321327722474226591210,1904778086091660389914297963159103542443562001881533603077993091001761969797866999,127827493529717290100710280236926952316429809343706721156301332461510530992137048683718143]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 56583001532894335882016980293369154947889719500073892287223883236472371179566394654189828201331807169344279300159872992741656633634350464807870261932318362819322125135231790021113932524565528441458358156731288470135526625728967787280903571310708025976808037476357333124075818135785621662502029720678797976036826564055312811372265383729617012400178240505486375387562181877645308248371066185605117016324212590914634258283888336364300210943937437402154805992049046680818455720465577539825603915071882243491202779790795358122397360536674685256148069603371147757898661268752485528606108001497230556178364372589548746944402904953534210735671275907439283376556387640853921507446425252045790018801870050391155735099004339089606873247005085546787899951619608774881646401075221487146094132275584449202064484567801816441628714555333875428573244798741615278762364934167706207822760182693423231055838407035576778455936805554883678586546455200889211382056329835344695496416421473813517981581642662707988051315843368013956787659368191763900062368545102515714116338194723393814631898981066828970551548967201987224519930949677248733704226255014311778130185449457355711395355503968465734833921253631587579559652566184995340683982423114641624403319907909740037394481745434314226835293907910249807388537334913565882169344801051097617010544773609711355512447680006539704243509870887471742852879447993349162469247482915125115970466570918591086742384509334707383386295331589997879740976371413199001474258835671108729904480258089438784909755604077834724560077667197666132882391270708852780361285854944429331436247996878238018237724643581907524438005871357717220882882767754561025627764998522510845317344811431007433788519750264645593547770096940070433055497463571366924841983577612379258813827219301852585963818042380269926467776743995323140646656673228531630217455360608220622139107081859435859240665061500646117316942343321939919007194774546230199021981052564708683961486970868821681899311538433842417165890096769472139549887605567730189576682166606131664632552761731574800591725440967474365736078009869019270966386511068611910153561153834396603562447024320413970907311230759958299044184486782079620160396473604765322393053401967120079969361028171360148795518838967776491238177331475582000172030636662293194791544039631402743251134857042090277706012036394970320563854508344937621608680460390843541323146393062864041265213490872321946654023925237615774847722092989429996544828482925907633132572602397594380514469430465577865365796473553189908746244322433239448384894475712698698633299692491271167981927727835730383300197159244079660244747015477463138037586078534960272206884076695807774005538234134798326621771868959631933683437592326334080589213611613416436111192609123276467340707818385082391325607344823909027536635921225091802125558135608419880531781881922675128288803948285996674101308236284433606209699183237798507667285799453175198165479879335317851278398857582093054798328559766768998362744891830993605395582730332046497848299120361485)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [307103759981399656179082906,3464738239995405510812224607027028522991798315595721472683836246861470,290170533644843099149215426,290169057184637907912795843,290167730046105242083796682,51628402230519513980092785628244292520830551308742628941768406,2248670961509864946656350574660313175959313,127825732570981483495796711190600874813073393717943455166859070073405351158007286936577990,36601799406991106025427,51628402230520975570971211609647441675791771319726513031751644,51628402230519513980092785628244292549845213701351498163955705,35356781332567462124320078564055813665259882231397635546818559]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10921743262318664243930824168498684508866301942766696497361533995047583960882511921373073865964651026450733527796583437033146243100562950051690640306378871438979334247787896539093161081303449509546452225807256604694531997245650799367871258576999419327991350966786499676548152733363749165359854470225043016385214041711525973641552946840251753239871902805812757204218063964797532670273894892430952465737905663782375208506942175637051866039682923282722639443247546683490434406725837818125147383772375208699013340117949745036090715989114372054587981264664187722163368360123257765142637370346077713699051596498078887668798407840205937541758960928501180782835416411064897083647980369518780932186798199388922066637441039491828577575622958865735234631383979535767965639536917685615402109675044056815924450897931824667295963430635234616552570823459228725557551440673723209066334598247152160150953058029012137342285585613942660674373089937500474388717879952071176632837899418983142368205631315867047405067019243693588355931102614315491042940308079662817884542135756938658625910267480598567935123362901481520897066829462930231407797598199260319966943406925294831262043098828025424951468713141295701849699602191404570731728546872740331815404239320439381483434736629412886020988343879579205826347622197809226266521964106624061337941466255373962330584396244559260532071567969672241775779291146798994637035723429562615831582507468658384945114654327850815883374767828186494023360922157805137471563705962544016812125297793908585069322922556040943456320984687852632066729883473166518340528683112760293844041609038429085738073233295787350716539937005698129030512286831553685078540100964952665807496818939681549171634736128554879757244873652049893192508565814235369066273251015383719078699939975191104859647984206327610424407670775821156377590781545562427800570965807894465693123227846597238258778916592489080904559608693521470516773946655488598238720053835811248417791893962537384186999460395690943255326779992030715253910041921988497785425300845528232008801762076925245483818572715193733095834784744331175772345581562285768246116904332641826598278392569330415810991419362673081574342836260051916389426020471780949992701717594314547957901998408086508933622161070293006969974985269675373224689077416745971000438563699572609666344265740217725051688173690533870066189382799514068093500879026031632595972029430074791303963540543908315242269905424939790004885901304816825748047681748208489253506393496402093114034631272989938414655446005298924961008334215909735660362505116749616891243864463055744123357358678521394393790368501167657165339586567732707788103909961498274414676307158627916544597072713159042021510854503383023582875372554694872286883820622931646855362612285403439367844920553530213243699439675672898904952578410368806072577577833181436997768415934274053347494599777980826138737601957906845073853641013879479208356)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [64313610587428160441631992109484804148870368602114,15603727120481138122045496971508895851204043820323584391191164477470472741659588372510,6302295194155214108898045120635289614358963840880085313601,28383230041605970386967147005322362683230586159861393624957420000182020171,304670559425987830271682636,295011107998866309462501453,20852545594347693079003287133988944,299841940742324029226362966,1822459324789465032247671531610,2139382855178826843498389612641,290170534185275054433675362,232513653047111641520799374284315897992292638346690373968650924191743676262516,3464723423825230713034683644248340758012403679249957065784837093730424,2297828300170289037179321854076,550802340579949393653063058530078807986977064938449026,1904755467908903224468247441796495721176995444038713416602116599121117868813723782,291384920277302867188099232,70273473788836713677234746556001969872510271811206002753339544038432363003023642072055554793962481826,10385831803403281015463050269534373,396614008676013265776049673489863707784752524605633159444393797810,8578357867305268023013788994848058324004739338316138589362429970898940615982940216316172752922807,60952618358253952116920,15603942060452514893793320870501794447599262583954385854375674683633567892720617531583,4512193729406930697103826061175951716531974335027211741384,1904769038288711022884402802455970041685020620513321322206799905225327309688678604,422945094430247279932066803987345933593442371621506054287283988804,25475944480814817207829395441789254,74445287366444833145047757908405856585,2466271569954772120498770585930,3723878399419406447471489755467,2228539928253491229706305448269,37634745028551598254415,227305653569562776970373456,3109856503562993133414639053138,274495966981184685871136544758338824531,5709671415984737790900041144030294450558183772,37635411631660360903005,383169562539985425053913739992918777233044778777979242,143573987109859426045422723119135861108,1495577856631578787639295355253,1904751845761857680913756954529895974588068461313268572904706933102947363958499703,310731571052487992084408696,207953688888859985364527481,310730685608772454025931130,5709682305021128763554418481198096366590896509,1233273917235684889644370919488732828379946418143898006,383170293469302631495350965583203145622800279883950503,232515420500836105191626327692012747929496764208432647898410855694015220951506,4169663750920885000660196272595,1425320119180197094898897422114750106658716748442260093458568944340436964812157414281806652067726671404343298291477587655276544960996,127826704253769101016468023758227471787326596272668685436355387138319044616156107328236031]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7815114213510820845214130613377674141866288724492246533700055518478748440115412242349356956668717923271369719197048010067620730553850031249184434635926424472856436547945156952389395485895102037040501427249032640868040394445590971644203298221283919171267992467110123978958059779828099490027122855191042751848597383895706033029832998184149816619173350351265569358553772361691147149348389748056634893228616241300532992029617160354290177698219672737743457369484696112870455661258777451555813498891611878796501035047549033339746189660651348688050638963222168547390261081674662272702063977903482766690867346999330290754966188890089786278847739095656006317804569686587908664263158910497937843521613815216957027515958638005149518194674053016659445507069892848974042161415776548985629906059179774732889776421409435579639719749063459425024647607156664225757634955986556823748560521806063646127571449077235413077695921852699801057730577766824853700051766574151613721792395961656249216994284882754758614057079321478900353512254463106487928930411677307212151130734572900457388001983638761854533718869085127504821497743649469817894314514203989419375359901445262691343732301698222640174127794271159939293862038303441610413814953324361119987700930682571858092649577622147545193837580669862107562473261785632646444378551881271409205248002271362791613423259867308050229304291169858886029008737389099128461553163375300164757009327843119301464959019247566182772771949596055393136239994355794450729979746144931331354708004541566848635336641216454355846223824707755081003731411216604092942669410832983288450833552710936011154303310915454177928903081719867564541937861408500933439722095328664755471524483579456668934088445215678914896898944194622115622839016902876272786241117726936506258452114492361580415144220563765961699417106565162604976261965291578198509062704437337783348851642659520364513431921093564619574072433207487515653198040331475858041066753123000354164791943588077612315493092749936823447179354214824091201871946259448432891509491375199284239840642492282606185639362854527600337869288601340921519012753834094582318230925429697803325264540712733605372494409665215209332817619887187504064329438273082978610780623181730865452533409137592944662421093808841513530951614347832166558729807337230248162918030679415679708350557511012695422630856796391191099462145386732368767661717615166943202585756767488643828241212482370098189707755940732816080055572736459481134355928537294776844810379844597089980369798469672178484796658070425277202017700034557158720693124761934177916770121584476932800099703711865500814953720423982261387646565135029513627926979374818861279795483961276799390141665575800980980025005460706078131731410930562410215618817965519376979619680646001846969951256213688086538554895360461442361793473402729671594259988540700607198855109325096119455384863933215084410010502698777289422610614713711523486647644656191345978584666288895702080977909860435272484736006449933751746605022627334922473674129988)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1047148401221480312797566658073403571991037402584495198255374941370637635388547011427908659884,102809362304504366812230042340591141493660713830394941742458108273728261498244163181062903830944099286,769323143817775159777512268874213263498892934322072538,5709682299035464675733943514521327725548940251,10385792145795528748373012304931804,12683955004660339718738798747336110723431641728450071770219384613432320614620352092383115607223266,252563705030918076910136990962027768803,85080896432399604539817131149016148964,1904751845761857680913756954529895974588171915793281318344229661494146225762675685,28383014287976290001180126585511797803830786049427242794055554367114849257,14318407026049481629844376046253218470037203947,379621450331966111025310703,6302379016025913286933109087038868541501829515924464741361,6302379014562939773196513794032765274309583109867680574450,51628402230519513980070999578877913224234935609999529609505788,252573766215377323733621186474532908031]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 14200312745190593858248312267427378315413087195071154288652714777480355830112722818244021664656680335015197983630062731098245504762505057173164248149368049894228518381556994448049077721171225959834786148326838517137516397579462882128407818167153681641026368503832962550370359568346038642406466618130741393059951786391117059148313886594136483339674559848053185608936582944819149933225732134630800427878049243425729579218399451547852146095497875135553170156863680873719875620223270800903826663097492510794756824677713396169763095676205606002472146395664022483846081779630376808933886321967100589573950582070426024988554033818057811232956864117971151969981148086732347662943224810948738134091408947737853858580386082041180942457672036046984056289586760128408745544320915055879482807317157443178141997026708574519181125312667739241596565861782624978914637422893862039915362324949903284482393254159535153832280535547592295249433264862015901084587469854827233599902992820498818511193830247809167878395906824932636726804480234768812024438146702416083753338094494051950993028715597483103209976582422676899846984049067709429987648182053605587975481614228872620386250436369269664542065709388205232947909031156012500078147629568010024600701278489410856796060826329334200612154095199157910403060242016755628092045542358595382700155028969398466445760090535803574091260454686781583347771938145386254612226141428130210258744419112645375863293561101271739260497868029569550744597587462769531673774699142991980027893164781209689164177957438743422392457556600321302577885846534493237691860714706133016084023156148032252768143156188585395947316796866233606696695563868796940267050984980855063274549607099523320534851609920130639326330203083004820447925704490676206804860253424227665619638144986981018326736995438007885735056196093180582425465936471652780810123909019695154182154679669517400263721372074461322273924713748429341138422282875552728814889323477836760028201815084747334432982954541232449291152344782670214890011212586557435963002125749701020244277416590204133918535364223607037049505595707069808166164859744252511601791717521478437579077048618951817526351907581129337730910949165210979318286166968786294026523507026201037870063071899799966191903554804813496237238855625721234420015837941322829652392131770303148004974657255811242634205699983196780680514699600714466527755678993313501388527354607088392051971893047006711841444423398227583242864937284867673290289964061605184946806863903089621619427992161344744987656824378891401502953365473852491315629054332666785077606978018233626563552958113920861751405114402689217524380201987694133386563793903270137807040097338147947886114225953442476640624173716070215686479088841025043149778576720587796994783149980907733538372450625717060104038237984786124699200654412861)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [769323143817775159777268780923766300623383575376702506,6302295194155526357448432063010468907557133157741456796715,6302379018583541152262189193895316998755324800322346691816,51628696580425820558882111574807553131696324837186533021986026,3464741531004225902106014286985739868799712742176095215558648732593387,3464741531004225902106014287018407641043838264393487952998663967747308,3464741531004225902106014287018407641043768919199549038254573646785773,3464739885499668586888475403255706324556261145617527841357893458996462,3464723423825377838596937230080441074236158377769944229293492599532783,3464741531004225902106014287018406976024122834668579177872098480893168,6302295194155214108900703576607037898366369995052163542257,6302295194155214108895386340164780205443561612400276024562,6302307178834461657432358772379368968693097757393762397427,51628794684087141195465698765009592396969104619487267728403700,6302343096698700701702477195214539202175174556700751703285,6302295194155214108900704063503725136887692051726606806262,51628794648155756148346693183684401852011652470108667438705911,51628647528583833246034633796934971992233418414001803855408376,51628794684085678801798559920866463050707657430533151556644089,51628794684089333447921695119386897924218179044016751627218170,6302379014563519619794264943909522280054640561808292982011,6302379014562939784085549535502796105137570547684263341308,6302295198905540456021138256695547687993807466054368374013,6302295194155214108895385690909766427456210366605796060414,51628402230521340946380545664767346693948179488102057235459327,51628402230521340946380543006149036426165334618843163506519296,6302379020410418198925817841649923039650678574892262370561,6302295194155214108895385690949390180119899452435965684994,6302379018218165742929463464344395790576254045408363556099,6302295194155214108895386340105330069338192608104925113604,51628402230522071697199207127406240145068432181317919711702277,3464723423825377853563444925600736585699653116563856641861503310638342,3464738239995797829670686274574765600644531047181303852238035911716103,646734919429464494080882959744617626371424920510780107074255858956,28383230043253885645671709245559771012810764611728399687026839508319743245,422943086027509947340376252360584722483607166213725637985195797774,51628402230519513980070999580906481093867650620806087222504719,28383162636802788323470572876648503192093239216765802138718288910927277328,3464738239995111256700774623788235077652843576670027060734463487257876,673062992346603790755362466665535234451206724128496531188585409813,422939871734483866290545962208144591338186862811960927124075064598,3464723423825353318668283465056240957911552775464455817345463393463575,3464723429449759088184526306851869076855061590732494367529616125734169,3464739885499668580901799098320652894858434326897560913751408970575131,3464741531004225884146351238238977770208746549100934245402975503920412,3464723429449759091177681660105554930266278084549793791291252081437981,422939871072433818188102683773620870489759995273243812717588131102,422942081421414294690675572145801632746091023775551456482239458592,422942081421414294325300162812411289197291864769864173588212624673,51628794648155756148346687865311847518263810497124005972290850,28383351367949999785544219367261479235473047067484295486435930034710785317,3464723423825353318668283108244314458351583152336521830099604452158758,3464772798805745573205992675331696837811626015694498119204064676031783,3464741531004225902107841253289833458367014960528594631759963773742376,3464723423825230713034683421082975154008441903368012341316724677815593,422942081421414294690675572141148929112666252296815028376329006378,3464749760737361488610535293033820445676257753228822789260363831717164,3464749760938228807002825562173139975655658731130817872257382048083246,422941679686939149269070386599978743170040217174467634485693525297,422941880554158762316891129395887386467340937021440805527224593715,1904751845761857680913756954529895974989667014414857535041198311285107369415290169,25962752094399687247816815367073082,232513653047101767689667596988512692259480833556478047960710075405154525392188,3464723423825230713034683421082975154414575435643080549647525312998719,671417487789282584713207497482977883946225202059127433161180720448,645089414872143288038727990562060275866501428208990155347602976065,640152901200179669912263083014388224351553220612089415757557148994,666480974117318966586742589935305832431276994462226693571134893379,671417487789282584713207497482977883946230038352773759630623124804,15603727120481138122045496971508868910614415060416899656565807114199123374380818181448,4327494379948750102902580663095200891714526824806469473078891290832202,5621571819971980813046597387272143164373628310746696123016829436439884,232513653047101767689667596988512781484245684501440282561931091148563828452685,28383014287976290001180126585511781470277336460234124956819005841156517200,127825732570981483495796711190600972892788374153357004301908679470913395827008601290059090,28383014287976290001180126585511732465628815867645371246972112624871026003,187009140617200258588545770800176144785598628319637354048213147164491621281809331754642773,2379065194944471020549531983615472891451383076247236826731179307470183391241514327,232513653047101767689667596988512112336642552820184193942915721847898498477400,12750704599532868158813643175653909227013025284631025056189556392433339117182699856761193422073177,2282726176699023945957120924088244552295868415910905611863966562058849088908864859,232513653047101767689667596988512781413460304256836251940655755525607684058461,1904751845761857680913756954529895974588237267955310185292320272911000994074340703,278653097741580071527968862803740790053401178181665600042452071539780654771553,5500252059969802933970595819380554826017742659176845709938483375910242,340173277405336731780314959974593451583391396015674816093477357743098896887140,1904751845761857680913756954529894513086578156321397998195572441794218373931412839,28383014287976290001180126585511732468952210494503562536716820498359790952,28383014287976290001180126585511803248345817306533777888311047058738883946,15603727120481138122045496971508913814887961783765485162361936152637989448623734697324,15603727120481138122045496971508913814887961783765485162361936152933191405797125369198,28383014287976290001180126585511781470274334376374427620799598995591638383,1531978879936104518357366954395042978132675794219895329214008275644300488201266938611134934385,189005658099954422097486238886954050115222360617668506059339413225232772610307767885770099,28383014287976290001180126585511803248348413514387794408166405543440657781,15603727120481138122045496971508907827115352160306447439834768931204926807658508299651,422942884890436421993471624247371732842156056597436575276019756420,28383418762878144483833446381911744727750620078232182840835724364198718853,232513653047101767689667596988512781484245684501440280143341546107767794675078,232513653047101767689667596988512112358427272147192065504650865185318400568711,208713946784002256839533280177427557769,28383014287976290001180126585511732462969061623557641157392314094786260363,51628402290386274888500988834217823671266115732163874432232845,3070233960267827496788071067023,3464723423825230713034683421082975154739133603383354776467430849129873,3464749758527331279183538921442374213036503365354263162079793051348385,422940876217946954250691434624488526633464797020611420027775888802,422940876217946954250691434624488526633447872059136815219330002339,422940876217946954250691434624488526692898008164505819514680913316,422939871072430825032749408306372419338094492923161659287414975913,51628770128227102294124954132408569067713200725829270090558890,372367600356436358984773035,28383014287976290001180126585511814146025353901591961364163644406791155118,28383014287976290001180126585511781470274334396187513173773800104029859247,232514647397405483604947461236278180077260465682929005586820874047957048241584,28383014287977294386530575588112860600125418932078462697105414328929234354,28383405302650865596371016536583356522288065646915931249387027312047041971,696981374021574437365432512788460351761844,696982702518977619131554384447721232674229,1259016059107283382797395232148186304551779027641604146750402606742133270520825496086296636858,18700092839518404165280734610130899372407754063142139016026122164209375333360599870912,10385851615274889953075740550147521,2545505776506883874185662705092,2545505776506883874185662705093,2545505776506883874185662705094,35450833960540160842977940792075885704925403778525158866311404051982429639,1904751845761857680913756954529896705918940647434338431540479932290925566220021236,232513653047101767689667596988512781484243690659466408601382510819536261852662,422944491828480680983747166212789496971636526805156022040042679807]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1748889013890298272833508324040100337284178130166598973388469861198825078987479550776030139510218421782972244739587218714728375000260508983241355019929445267067209920732118410240106390536468551535979418881646104463957312695358355302813522374516960454239803247791839618043102686420795275621338710394720475571856352089759198885981804653228166510879975675379032058085967734361094185749727817386967281356050074521738279576583082747455243864821086522862258440175132551320385331373107069708617463492879356274314859439409375611502712106712764146617555358172001186180603680670770772664333288591395702107333379672598674959809919798840484014668569562666820028757713092142817179794104912051008904816183616873598372069422843953840089342385339353371416187797139632757310561250559302737166964922051052710519254229812951588364998169639498888350236374088483965080090085964390500929674730339373847323043392405252247398331890133371864684988751070520515926494629601052285990299285828588926411091061124959699349437476499785284820204148354233114770031211060373907475573580339142090393909062407395455527677439269624499593413394092928359103810606994661117211835403636168913515705448458096675294063026871605283522510812045893838333094679514923877628839263962547721894091872881072671861128337368484298933092009604227664422220446041438947502001605731175523214897599503377167475684617508121237291197810699036175492470435564279170776418778687164071993520846544611502199671972529818305477973247804349286717469725698975202199875010203102244383568560003336666752806361421551486213325422332064449002251676618293959384020521248267471435060622717392851578598801369286521992318286402759672931063564344469904559106710241893998735948180548080233031079535615609292473955352457429411454002358782745666698776781874233394660292927498121935553924468207155426119184485759967385122365477753320583438930750310103292112142065569740753526323811499557847191628552807837920632460386257380105133320821046292297734283864903826079209028548680563575035045905899685015903634011643589487839943908497418992676479571628997530723883151468668021985430076679838970940946683350647108102419064457918782790094446663744256545003197111687772708085912821116594640354894477298878644164884463389009511980352431680304393221940793472322692515800885443599113764115087325537243148543298229380760365580037879622726923592155741862918843590614663301733915008407755476213883708344730262661223792034190235523280672852053777675750403465532240766849713856852116356651431215841831229829333248337257421737272211012290678650522214398944465796022114070115254410416366754330851966766203164611929314294710302999624901454206267040660666804510426549935088193009994845507442905180923475981263033062872545609404542698242033444839640369717803833997598865279353172294259671163490488451967197877523554607613916336528765706907238929033451966414973879310836175893107216742229827694953691968902762883479110019699482598916134604679983571213911376685747158094135817515294717282550392467720375043944032207214171098043175641568406632484782015541152400446889522067468764010905649155076542227909776521466601913986022871313265285328605662038714248672979267425526992133921664144377997846194013976190768611679542667209816944823294155022126242294859694381902225090599682189745387051041390853777439619801997252097255610984204276021618869842069646808207434338047803481775272683974021573314970364307387086194594138605990682419567753038848193492817177067082811636846504)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51628402230519513980071002904300999001246815694002801389874688,3783299521305122719464814521858,422939871587364292540454322266971386946022398121074716457414438403,232513653047101767689667596988512112336644546662177871316725077558488918994439,9817330049532093913922434476224008,51628623008664679910735334191057561035715030600106147923111435,3464730012473011223640475499728852813648528082948549633027671892176402,1862087911828140880508190338580,51628794684085679381617935082662664730636332519390550712135190,232513653047101767689667596988512513804487347373568109128776100119203032608279,422941679686990042410996035163680311219870089862135221012391013912,310731275904538832265817626,6302379014564099439169426740111202208729729419207448473116,3109815400085126236027799711261,3464754696045829981897258762263584608051295211333209134062897487687198,422939871072430825032749430084444470472861006932301253156745260575,159656362614661993269999747152100998586061312367732412027865369144204384146935524698861101,220050179884031031414599214,422943086052041860674414697479791001210169698061768503227099393584,302259497341767511475596854,6302322144612521423546264782065840767034504457729372073528,232513653047109995614458469230048122867729978636810532983685277600015828921913,28383162633512583487100735007789495374332079457639623983373047396499205692,3464723426235883008648204380266230257925433319784742813364132575981118,2337507670653596717378963680831,14318407026049968437385424629192519801647050304,6302340103543347448013300064912017177391829428643673943735,3050424504739119251528302046984,3464761280072731759182325515583626897140551458575955989933625223130924,127825732570981483495796711190601021971560356055560190821421246171872918732720436939829125,3464748113022455168970519545834469235686460133479522629288268542128115,70273440401800647945448435534575822396751877226989584418586806263498462852876745565093988668061691903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1650145799305376831506001976868894729955465314215911157196800916670190552772585213154379959470409776584650833914204067795394629477574580183435242590711220900518901313523610107397052786834417826901260271212038218757589485655078292926471174712240144343505608051773534233502301822043317977497073134591380477991536065508625366986313697177458231455061776868586078812950688295129595806462066829304033967629010448706068070600311466248711751411692903932727165396906429491398411118716837613470984331475286776407358694463662665471734884102170471422112065527888510768292281802899084028548923031358571496460303721058785831606526889863604799453201578135134550558273594567789589564446755123053340444954609765425530445081411613467117531448122195510668442660667981595744836838050671640381174395026323400363414168126712450807790088441499062685408150577752906883517147479987438730229787472837331528822692277599727282930440684921882878261856851693478855708786420873542865997616449179540245148268827437820111698382648096845290383146791468893228735283817387051048899895748913866143337912093011079098325032661653783122974271731307479604322137297496657140890743790287947572709937584886354712888394669285021558234969640004584558255033435268538100802744235488672330377943119372226206125501631227484044839332500048255244195418266992177390505800443549536796104352156426881928036322014527185800911047838361794037403599509794027599583278002135104532101001218971659692174140995583006400777685948312640335919987099428861396684878472335138726185536134565514018516331596728632132380299761029433638415143691014906614601659992266256585905970284823851695395689534619212688193288578315884978142784849525243979179948360728774603336687881214663782621538708753723305236310032203377856312443010939446732571719052906053800799749168796240099108159029162661619486589282552814924130293732687028332932393266221366775571919660716029018797881767052756943547015708346729489034277262612970690516490715473000300455888624829935710946318859244888900673304285998574632245336086603072316223750792506663214035251597598751384955532229164251662592737331594856748631511674208841895374097873467873756360398286015563491109257077448969480663733692547728031705565812213112773204456795181585916210367527502296083528972119272809694468644163328755156073157524587442167185610017111334226773059171869412184830422772140022270285779274082269108561147810490887306140335948036313984657520956085351044377419644422950418417185236974494318099797846754437359947136964769713572726764359647263226615055472571662956799941923190231157440711309469483505660390254626604665031969993134185748399954549140239145113856096761282096822885239802146551562969231409410353549710947960696386365678656805674680310382463805447180747317501514085035707102290059842423073717529815931046593884433834988366156962224008636612233098802370047883920400114931843290338858396006403357799299978872088075688193278488655640)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51628402230519513980071002904301068346440754608746891710836838,422942081421414294325300162808423199561745044117744273462345871494,769328625920818780275061043080080221849570958699147627,1904751845761857680913756954529895974989667017741173096314845645856035912256074093,422945697032013875226453822681033329896517511081241779561867522421,3464771150086919733863241118164364073093877825972193423186780094738807,6302319152918848213149579464108120482549344408927504445816,51629113407228256253229226401493326403383485023199227919937913,28383014314306371639947533400362311054706468232998923966733890384293015933,26861594224124881777023,9367552709825276307418657077086659092534520484877074149764,28383418767814658155797064508376652275422671593180390437736463954244546950,680643163324260101222610276660983555010952,28383230033379251363700221675327212923408763550500680334804250155524829578,15603845727770735740414917525268493871255599313251982536341831830979787104026736472459,3763492480381408793662777602445,51628623008665776438376745941797430346982496720041396980167054,310727142518753657482916239,3464723423825279758882321768586567236842425788766001932717430653858193,3070196483124643542324197962130,8475241526904721639292103560105882865450529172,232515420339064909067424484260921879351371800060855155355547797932759732990358,377257299123705674526249120362350444662560789832956760489859710009836504560025,422939871072433820015068960644621165177186028889721068785633603995,51629137927156910330469308468308178644830603137304058628682145,422939871072430825032749397412684380150235694611280743041196110242,51628402293379430241754678011104905633056718151132268358545827,422939871072415858524741634013962787616365032114795235402327208417,769334106551958771161004306898202907910894668446183906,232513653411112060748326691555964304599419236102265523148534638309506739876323,2525685436809362808860304552423,1904751845761857680913757150776127807372480836144412496034935650340766943856570876,5554367785419945979938534056897556923393445764431453629215338604868095]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 378848115879189491007536335232482476307818927821998870515558766076630476641148428604017043159261462686481382996184119370576097476851641537459213695031052225250861906994705976303113927446712758030227502413850922660821601786099305563163470432552144555198234572821807195352392414181625808501923867289490555355181182275271329109984786511154902436598491682522895274014596659670991279060440999320920686342885196170908097081987068511696844201603807283784466966681195327070992533702594686780997725093975409030810943314432578632312960900975211862833944586317726668819525562894671046213082448531267567348400156746128447528204555616600861915663229239854532733391924261415886476573837424101416271092290304533403130123214654733089594165848199572269759183086033229632123391297827853576995281444175644804564099176886565212216965065335884039467522049819381690975755110625978322743687254850832047272742717976774461274969806588484628588770969143676685962834555015671972221990612468607104692962594532191559784733653880598178424999872500212782178152678820853718476709178093026224242055100293957558865924015917615343794309853524680945296549914497439624714096695057557463926436403297487684332469995898618401242356754560209553552726273581676297076136046176228473712742504653827347271213601633309600948565541069463303565434866856334757607900622239440394004975631529329985747533308735297790427590469730631986188901766314888443748177536832778972743409677209691544509181254663584292666091514593734342229703648330853378566035339080850451024625785977400115711820361870701201783984943344594492715284863791045824460396957440426392034339235946963524248464175290368369366081751081148639773421144585211490577492355665055335945149087262075161274100547811073975005923610362926837298652208251219163378448418033619161910552391081537712519882094881776427772388156315975051585052641735776060591422760846962671099005018700786722003326693996162832463514545697512172909708893958712226566118806841313630214185806741147961880175150914005696552286689377557873448230447500880457850147243326087156169462821062108447371016517580977785968106476443998377137343550520341214023690471741799250608873936438762371686466820415603982844065000060750170371600163746583475053277179178098780038610625417166646803410240315452217377944370412713719195079223941355816390993104778279390872665221953621100292763513541203800087404861648636463893965378269384067081531050627360256842983357284458866025761824326164930760623868549598565985700002751879313179547031007367852198499055558836339321798064335605407659070069802745998135024186484755785857717380020487598925936385938235912784914600397399568738346967633891917263784016019833914358848840021826574624060508406022529920717315711685831509998496951642672113865015758555771944026187211598726703381171558598195850226293556546814553639925051613564042126930037857195663589975937538454787356178022319784068160517356252)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51628402230519513980071000245844829159584569808215951966941805,6302331125540261227906285388694270094339841430326896505454,769323143817775159777917917066286296907371879347794543,769333375801140105709545205055786549769384840479912562,769334106551958771161004306898202907910894668446184051,769331914299502774806627001370953833486365184547369588,6302295194155214108895385690949391389045719067065140392568,422945898144579456598528786473072547297477283621061661864918004346,422942081519592786356199131281030366720599807590217291820646543995,6302331124078447380142603041766603761567741333609880236670,1904758182228151377102822780756548701411135578784622225789819830236166517157016192,28383014330763827865449220666432283243986458270585989032489148072945005185,3464734949790274886862905764780419975192554091431144555799376144118402,2786699488504559000967999991299471087244810698865276999993933646533246800938971784,51628402230520975570971208950217587381444042543005767438709410,19489302080607254023372295481258099780012703967249151150449695028006317980953106199215,1904751845761857680913756954529896705918940647432310200483634784221529475836850865,6302295194155392525753321405055857834648804862700910031542,51628500409011909986899760204274248568877054407350724198675157,6302382007718292999661770800963540820725523074120999514838,3723878399419406489255348450008,769323143817775159777268761081664461042364191758824155,28383162621986618565532540385400568209201410805064084704709657817439515412,3464723423825230713034683555050811793244750072374298664483918478586677,51628402230519513980071004898548749826342077046261336404931385,51628402230519513980070999578878002412737868011125841566380941,3464772795590815002027659878173741870845058108834552426258619792896948,422945897899269409427204574968392509882361663345388136340584149974,51628402230521340946380541675947138302652221559717485893399525,422945295297502810478884937190510244586059839901819163074215818237,1279386420267166097216893554347848616223197584876314895223162730136665660784497136824956236799]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 189319690905922402251622670714372946443371097278819678984443455165608243756205930797238394667429185379883121850692278118520627456971592403912731793589898199488615471017389653443951139142285358252370506702826399556350520173694777383173627908621399950267086404797028737687349572959070446376625005264861355338953031193936411591194285220248433773576773043956714099275314797584815503633032957291472998541000436622924431852715778164912402012016823077475949020351541310340132944784513333217234884917543477704747225477955327474548149108839606428187486277175435860961722215524744655201682840229531738918417738962639585971095655108960573131208258917468247250865153301668936505546651865038594508858164504789464353705722340212400450229800486045762951194681937781409719861075708321692024058666320296159513574991891364902527075556452189353371393647769266498451104320060794712403968819520212490930338944011955487417515417129914293351400876302098562866513193188609957901973978565047088524208846877894537010356656742555639207832817595142477086092355251163121565014920789182362663013324735230830046438904732074880271181531166454554886391807667232701939626826996482300604322251923067833965113916899152921214058853401273920316210383347651466170060775146467586093004393331480721629885353172365523430321017141246447772152798843262743654697071755324791365111201806503175126127329145997554370035760814729667265748026050010061014194577605610320718920714545063657457822453402218164857208645537024568072843052571486071688816220022522110794439858876875640306775871920000510596864034561381660337818011177369862463001787031389926198821657684573795512189187456003722871088934709413366511285837303690972990587656574845810875472921824024441691870420763976039581924474180936528904307104218436725542378928699793944480170772030325957464642925108084677218192023734884458705723174578508849035362962846653567381975607794705191120560257924094092275714086813543107714483107654365859159698895319484357874350055686212743335939772436924945182867208130893304870547930402948690165447512731110746414490692486142215969545993644595271931772401069232145288872032671575075380588502493594434318897917945887057473335634637676646121968521344449931831685855004119923226143003403944899552581526877072823080172728636978631853030860251527991797376433006693135364630433831905019755633648100529479669930243123337997631769891653585765130524129792970193136323632686236575824372266906174527278106923909900101448639656619205485335655302365766547546867877957671883576664959339682753669909549332591156689529155672036346159131616680767128070586931680419127933353977515989829357631273325924860108977023640298828731706138813065501317337029963125938631699076689582230579981383736537698472824262368913927474987959108362024268137841823009107719468330727830449812482167869057074335136232663232674732506401973883743566309035532897731361467040025517392950953476229951404402578910840123246749968403381610147330867361255787564)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6302295194155214108895385690780995266630133076938963825695,51628402230521340946380541675947138317166267352850352271799337,51628966287656333127898824000178719966448302922748297643046160,51628966287656333127898824000178719972492932020821443516577244,1904772655797149385299594509185003797783526240353835275158574269741296937541285375]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5908796113708141595906743163093381726496523671623530875495284160394166569232387730574939917666084415866830616955325076028780854154603568695396487658066226516399183446587194484164920550109937769314445988874754463387181133947335519786095469919144861351103340751703457452720322235776909468451740352721483846391839835019988500682314628256186971974357096139423791133848308466989518221345980173531195266990490580226738923936171309315622328618915418064501120161504480262141242460505111168008539365372049608824216181724152632725648194177534748397387970788094586869325486242901721590234954182080543657596684931072459971092917449627724622891925879228762656581554745595026284804667146394110594286412866285212957359223596587582901354894852542615211822656945968043681702062004760452319061786720268966440344206919790740260003461056993242022522939233485503260327028782273171976323591568379795926375500725199188297086556349902412586816910316554987711091476787492426355064084073473407707231951610184490706096963413407037384243526679511138643383598326469518289287978640633991879130410367991386006495415449907946290285414232079168900110025201154364686729099384354036938470849226710275228892934733374522165268450819628536288763328617471077786938497276870364601580158155312571114960083859019755143276779094952897364898528591594442310525123559826267974899559156205093318648965342637334832564631611332515403426036099251249003310512078798969444108383921918361642234256964283946759388858677542746188135353813714948969860841779753432762689779521897100203533985954570590978100540363184585127509001487471601532431955885308776816256676614461167472938034616066636568554144249447689125096077466107360049554936943596965710884578697031402850492461444178295150676002805665575320664402245550629233592080288115932377913511034182657106244454999062543346991286346561872018207959372949643521255354394760197823259615480163276434347340785738035398070704429295188106425291500248721830167081102970416422300151300394885002041651824502777948857975593006274757147319582121871311262704515319219701334866548701399135621890833870529893385479287198786448298982400050559361745393180402718966973959871194067355461902614963609338913468414483511280809686759289934403063104209216293545261227967289975156784554410498875076692111958695735760938709933434636341807196650850159218360368574547548074120250410801331539036061212518524180056512190711552203284495587907334266671631780406568883675324379413890146015726382293406229609026615318841565172151369542956774510208498625251183780936654045109524387052837962163133456266755623584276663628298691296253078888307547507211326047931453953058352650973022644656814142341783415982265424673954880655769967193868846051717477535028748928419110581243473965321960372716545012076287923124)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93911516579318256808748628061726618779585472640685]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 174 s19 13824 (Replay.Compact.unpack 174 13824 653778904065245689894059634303961709912791854697075434989747770236708571383419296142421306740457378955559894084089216866729194593548525925522974552267548936781363035025134560127521049201148296289868313642642193697443080403597857645366202689636078207660392187344684417075784582667913325354339674443681391010986358236021540309526825318533033999905397368505059762282799418499891109002203952613351105661827795753634661161557329246520656164083539189849741845370467210550061962457004643586101967756162197039881371932281313540945932562243766433509929088335080528912843946508440942561385157195439358769515515014288494707485056243027775842417207315234027919789347956909871478781580495298798268612472293866963608725861586446231851533093197553547999659995475252850403243220889487952930878699248324735640785762256505251744144842998875074611321956181103624914698432536486950037762185329134143405124572686966506140893764755963084380438634830076026580944652346646227841009956983071398134840735453713318778457305197415653407064709491122113373026560385139659420803419967775184567618858119736135027853601714210386788587029108)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187728014568272382107135756381178726839134215723221935718400 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))) 13997
  rw [show get s20 13997 = 231584178528552284187728014568272382107135756381178726839134215723221935718400 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187728014568272382107135756381178726839134215723221935718400 : Nat).testBit i → i=40 ∨ i=44 ∨ i=53 ∨ i=112 ∨ i=128 ∨ i=157 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187728014568272382107135756381178726839134215723221935718400 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187728014568272382107135756381178726839134215723221935718400 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187728014568272382107135756381178726839134215723221935718400 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=53 ∨ i.val=112 ∨ i.val=128 ∨ i.val=157 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
