import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934023614467) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187435657) (leaf 7379454313395251101828))))) (.fork (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 7379454317793767399558) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740957921293) (leaf 42333143965709))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 95117487743109) (leaf 7527046286980976582794)) (.fork (leaf 7527046286980775231620) (leaf 1171471)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 82209907429036952849055752)) (.fork (leaf 114909770817677) (leaf 6493974569610265067656))))) (.fork (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 7674638256168252833928) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 98416291111043) (leaf 85222285795459)) (.fork (leaf 98416425328771) (leaf 98416693764227))) (.fork (.fork (leaf 1220629) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 15944596496389))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892))))) (.fork (.fork (.fork (leaf 7822230220957885309060) (.fork (leaf 1237015) (leaf 30238247673875))) (.fork (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48929945346069) (leaf 48932092846101))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 119307280507029) (leaf 119307817394327)))) (.fork (.fork (leaf 119307817394325) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 1269787))))) (.fork (.fork (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 120407194820755) (leaf 6862900449933387776138)))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 52228882915351))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (leaf 88521357582479)))) (.fork (.fork (.fork (leaf 122606352326807) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))))) (.fork (.fork (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 53328528793625) (leaf 18143888220177)) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 106113677861009))) (.fork (.fork (leaf 8264866511433774596240) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 55528357404707) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 55528357437477)))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528894341157)) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (leaf 8412526040113757855906) (.fork (leaf 8412490009117514285188) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 30239724216359) (leaf 56628003282983)))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 31338833174565)) (.fork (leaf 57728186064937) (leaf 89462576903014139050622984))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 32438613270563) (leaf 58826892337187)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 129204361732267) (leaf 8633913991695816810634))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 59926672416781) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 130304007577765) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 131404458746027) (leaf 131403384938639)))) (.fork (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 26941189365777))))) (.fork (.fork (.fork (leaf 26941189333009) (.fork (leaf 26941055115281) (leaf 106114751783085))) (.fork (.fork (leaf 132503030849709) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 132504104607889) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225878470707) (leaf 63225610002467))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945179827) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 101717107859607) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 31339772813353))) (.fork (.fork (leaf 31339638497305) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085)))) (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 1564735))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638576148527) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 140200551768223) (.fork (leaf 1581121) (leaf 7121298999747529801888))) (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)))) (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))))) (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 119310502125705))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 42336231399437) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131405532717255) (.fork (leaf 1712209) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 8855446076609906966728)))) (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605361361107)) (.fork (leaf 133605361344659) (leaf 1744981))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237781)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 48934106488855))) (.fork (.fork (leaf 65426780905495) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 119311441649815))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348761)) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843141784) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 68725987057749))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 68725718556701))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103053766869) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))) (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701855)))) (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606032564387) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132901) (leaf 9003074085041039229124))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 128108608643271)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143297191) (leaf 1908841))) (.fork (.fork (leaf 57731273498665) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (.fork (leaf 136905372803273) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 59930565189677))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478765) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069)))) (.fork (.fork (leaf 139104127639781) (.fork (leaf 139104127639725) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140)))) (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324327) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 140203907735727) (leaf 140203773452463))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855513644349823500462) (.fork (leaf 132507192107241) (leaf 132507192107185))) (.fork (.fork (leaf 132507192074449) (leaf 132507057856689)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731)))) (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735)))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))) (.fork (.fork (.fork (leaf 70927023841377) (leaf 116061638510497148659695680)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3416479))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3195149)))) (.fork (.fork (.fork (leaf 3326221) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3162391))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3326231) (leaf 3408153))))) (.fork (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3375389))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3440927) (leaf 3490079))) (.fork (.fork (leaf 3359011) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506473) (.fork (leaf 3195179) (leaf 3375405))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3408175)))) (.fork (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3359031) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (leaf 3522875)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3178833))) (.fork (.fork (leaf 3244369) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (.fork (leaf 3539285) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))))) (.fork (.fork (.fork (leaf 3539307) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3506559) (leaf 3178881))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 9664782352)))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11678048302) (leaf 12080021511))))) (.fork (.fork (.fork (leaf 12080701492) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979)))) (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 102264245534736) (.fork (leaf 9664323600) (leaf 13892714512))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 102264782405656)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (leaf 138548666662936))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 13892829214)))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 102266124582956) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316)))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 102266661453876)))) (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386)))) (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216))) (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596)))) (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 0 [23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [23, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 0 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 19 4 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 5 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 63 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,151735020720143,151736094461968,310099059052561,327691245096978,362875617185811,433244361363476,362878838411285,433247582588950,433251877556247,59379802542106,332092513292315,340888606314524,340889143185438,393665701318687,393666775060512,367281180872737,376077273894946,376077810765859,19596021796,23354118181,27649085478,55572729896,57720213545,62015180842,57720410155,62015377452,62015639597,62013018158,178140481753136,160547220000817,477242008440882,512426380529715,442056560644148,477244156055605,512428528144438,512430675628087,477242006474808,512426378563641,398961164933269543421546555,55572860988,63089053758,55033827391,58794152000,63089119297,63089512514,63086891075,34536232497912903700549,169343313154118,486040249208903,521224621297736,459650894303305,521223547293770,521227842523211,486039173369932,521223545458765,21745864783,25503961169,29798928467,21206896725,56109797463,59867893849,64162861147,195736424386652,261707122053213,477245766996062,490440443531359,477245765029984,490439904563297,490441517404258,486042933760099,486042931925092,490440978436197,34536448719079703908454,244119770468455,512434434576488,525629111111785,512434432610410,525628572143723,239722258862188,525630184984685,525629646016622,31947657327,33021399152,31410196593,31409672306,31408623731,33021464692,31946543221,31945494646,33020809335,33020285048,33019236473,26577834106,26576785531,22281818236,66311590013,67385331838,65774129279,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67384217735,67383169160,60940718217,56645750922,302267762492004626020765835,274909317206156,274909316681869,274909315633294,257312835670159,257312834621584,257308539654289,556419732115602,547622564827283,547622564302996,547622563254421,556418657849494,556418657325207,556418656276632,538822176313497,538822175264922,538817880297627,279307899080860,261711418069149,560817778692254,547623101763743,547623101239456,547623100190881,560817241297058,560817240772771,560817239724196,543220758712485,543216463745190,279309511921831,274910926442664,279308972953769,270504289996970,560818852565163,556420268658860,556420268134573,560818315169966,560818314645679,379611858025047785011482801,33946116849130403926196,218841106616742743149580471,27451673835331179581626,309522645737434884140306619,295005647204103767823323326,3367337155829698736959615799492,1851340786573205404646491160354512563736773,23909610725211147210952,2416152778,4026765516,6174249165,10469216462,36780085456,38390698194,40538181844,44833149142,3490025688,4026896602,7248122076,11543089374,37853958368,38390829282,41612054756,45907022054,129756600832231,116561923903720,129757137703145,120959970414826,402469848453355,398071264547052,398071264022765,402469311058158,402469310533871,391704363136410020340699376,391706724319651455163306225,33650680691584670011634,33650536567599693697268,394124871286943072905269493,33945864629959086248182,191337842970871,200133935993080,186939257491705,481643276636410,481642737668347,235322603573500,222127925072125,508035851194622,503637265715455,2476167837747515523381427867904,110874169601,26714110299565811962115,37635807919851809476869,305892768649057683332468999,257527913381994995692802313,276870726549865660946780427,111947714828,110337102093,111947911438,110876397839,114094936336,25475964284228668315065503156441363,461828554846805744978694421,461828554846755158853521687,23041778044314926414897535674814745,2535534551182010454857556201754,2535607095586705494856107430171,2060145022143449308805405741340,113021456669,82956423454,116241895711,1911606725867492890238977347873,3050424500902124420003460845860,301056917940763964056211750,291385511383846930658562344,36750364204313750999338,278084965896596592349352236,19797493857452180194914308276293934,31288614639056880046384,102284235058,110874038579,2436495720376259463441191375156,297423793991242605182685493,309521760167592166357209398,28042366043830084112696,478750269027835068952154426,102285480253,696981374102783342633197795423551758405951,3819501137640591681,37783490022612003590468,308304126367774272855937350,2198811231504886504404969623879,113022505288,27747218134252147839306,37783417958417406103884,309521760131528172886528333,2535592580064073812629827588431,470287788290532664729211219,470277161668759962972721494,67797605706495997883648211980384342362,309522645683378482124132699,309522645683378482929439068,84567036254,3119739471842978618173023195487,664302963572076130396118206641637491347808,3070244840157428127491185906017,309522645683343298557350243,2139382857244862184151906390372,680645826161727554313344698854611398824295,28485214002356463538537,20771653687573164220604610439745899,83086648552810605844948581005076337005,309521760131563359674536302,233350725533615477018628464,309521760077451992008266099,170161387157184808187556202357419348344,309522645521242299274334586,111948763515,301056475002715806500065661,309522645611327497235796351,2535602251470738833650763174272,20771653687573016646671820025696646,3050424501049752422387882791303,37783526058004213338505,37192671763905632932235,19797493857452180357032899745354126,111950074255,102284038544,3773381483992414502928971338129,2535534550296548722723844034963,25475964356764217491936660864536981,301050276302176920407773590,114095002007,10385831768338971542009828030419353,308304126367774272855413146,309522645665377284733538715,2466266734841771506305476989343,3773381483992360453135567819168,2535609513438380695726400180641,2535609513438380695724521132450,2436495720376259463441191571875,2466273982050450724810612576676,308303240906033336071000485,37634654943360616010151,114094805416,2535609513438380711117683921321,309521760131528172617109931,3050406367162458202950262493613,33650104160455031427503,24339961175909654795021939850645937,23204007592449161808782309384982963,25475914766626949163754738743677365,3109780340941191454815375233462,4159629665732441675994727584183,301058836456188620449812921,24989077542822864908519858592584122,70456386216624323759461067773664432574,23041728506159402222755218484400575,111946928576,372358007887384040822149570,115170382275,461828554846790351815905733,30830520495764186554687255288385991,116242420168,1938453072505124126963317885601132298506698,8730016586168116809915605981135027451296760738395345293785,2436528362258832773967503987163,479948568225676996370371037,24989077512599129068293976579412446,70457359891139638563532955323616924129,115168023010,3060294170850303987673679401444,309522350517465511801360872,24339961175909507221069350174233065,30830520495764186410572067213316587,116242682348,3773381483992360453135567294957,3060338910847023991884305273326,37783525989826707558897,48414820494896976320795714968351686000026272192607726945473022,252571494288321144833046059166883025407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 487236553088058589425875033119708082108819493985327333248287512051000780766022452573200647633549701046847582449113506806403259982140217243354264424210898782491225655608147631018026596961613895472521761561964742574692606686460911608343426248998084115876907593769722584248740910757027703466464296355305342731148113225446123281683351937834497818634282980529722630527201032075054026199094809909973554981283386214253041359881051197211084029160876419839252403002628669734424409228937591912601203547023153866784666017864114306302195037098410372108117240222921887471882335113522211978509787257226399642788503420453295716774044408371969463051928150307427926669918654336371074349701377887212579543248634363512561690999332523200648481578782892581555439191538074724801694177432485111559313598072084040978632388624269677184257264726244458485369578297803654597992705458539165144595190879570361059430284944805447417326172274430568202725216882097526245490969799938800796006082266266764290847186734134011442375116617555458410263852086605739722352202084348415310897126595267166266657691020132685451939637485851779640828659196566474149356209939886171447301654420651207973853082035557098540589290842112839383667697015467183838625311514806668435013944330288578124655995969417287737515183266872708852753039836516861345701987244014876821151361095312886106189402069353482102893514236217258446296586025807795760336326616489925724735825912068760265063210472244195798389430592531522849580297264340919960590032755834348195199350375955807611775231296603583211541192248078531294842311299195523220029818316753235379334176576458772501636113321484938672803526422598215693810257880120911637415846751659869734916481390617131829524035049203423537400583536537736663418359509316817934225323763718255917855469348969789481957785796635418648030951028962920780058025286801009553067391698864666938209221553247987425626341206435217565254959269738416485876953203463077133522223990664326736622262041683862921194969565817419650136131682947023735327720984397006739195878926028048997387398281071416040063173523621068752211461574969399256492555231381192633387789187546902419116014146080224115177608784599461382039814563452073327230077491426231222723487806076093832786127480792030558518952317275730217543213459455107154360493083513304380725185306715662266052674606611451269164724374665542661614231357314125318662871218527548520092226135796724205169890356010802590814087062013582435586344732670876077014185867676788983460747442806349142682594392703096815713097920280329966939423186458027102064695063178640517573353290703897420561789674536855219651831655547173170613183749389728182339977832252011096374976717025536474949008743264648231543461160194402810512373754655747126533266254281603512798106637115682506704451334236428811898045766492329675186798674868338034650938953439508032341127712918141402790434186579011041928563052744495675149140471284220145683429142620316432385480962899694014305979452740641375646322394958608703928623063687848432009181636807820979353890134129855930231173704077783791381158707966684935613395623773401192525975092682695717330298095413501207568141681482304456194127083002037529872775625293987211921412273357275067391894162837317253831667702391715483506971380701591651203901402825783497474053418906954476955568239451400210852190049548767377988549604001285281390449353393117355257453194277891254661679593822581314090392873195287422627091751872145086219725911400357254975155209336520202392281203806631789167487211086169054885687777711508321633172282001662001125168857572431566533573133198040393252374098530388094755275688460860227645418798133467858970833322468384103176484364037805738249003595101098577975846907427224854901162641048276030912143376917687463316792474205751106041969818585025516311979074684809709734621937461435130774713324455946680454372682803090370129863526565550779218159247554314062558811637949172633008219242339889137999088506575594244431139839537720775115467934935926660231047679255700459007033871380683010143757588802531727207941484949603870294564259361646663222651197223739415686049267278605295276491716296676071735521450827343916367551834303924730768479026320324653038290230038291735954151272611842)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25475914766627096899847914417197602,73112570400034631188710815710216786505,22716853402797709424417319644861003,22717170333583424789525594194350668,19797899912666431536179420566295118,2535607095586705494845100036687,295005647204108173386584656,115168154193,4248721444857843329249409897042,3119720129029576518541408604755,2436488466673677722497690833513,2535607095586705468456820970156,195868859424670205243167405,227305210955793596409877166,27585315141253940271372237661835952,116242879172,25475914766626949163759140548285125,295006385145928715806053063,1911609144309554043844301951688,3109858930269051490465220039371,309522350535497500080345804,28558900489821458297999871284515534,2535602251470738844641315820240,459410555597551108461859537,309522055369566930322854619,22717170333583424735482398665904860,3763492480676610742045980365533,2466271564641623431916009689823,3060299007143878265344639767268,82955506406,170161711725250023999448101722733056784,84566512444,102283252611,3773352469772257303686535320452,3773352469772257303688145933189,2436495720376259463445486867371,115169989565,3773381488715303467134850044863,84567299026,3119749143249625618192473396179,379621450313938518376616916,5709671416650001142840271284790201343992959972,766329623758194388845846287571297940266479944274449385,23041728506161468258095874416710634,84566578155,85080734083956028483959120700346536941,77103986340849304360926141043612718064,3367345621852282965716307153905,4119990187291991602618944328690,3783299521305122734857977959411,3763492480381408725488492254196,3109780340941191465814249509877,3763492480381300654490599134198,113021064183,3070166259093691429063660082170,36749337333016075899901,3109852885197285618142229107710,4209121870120538982411681272831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3309128433974275861030882502240522784410975000459811282961827260758253699369542685139643595224964095157339730390360773548262448961542021384028870742429703379188652430094502519801601393144871018935809429067386940922540633171365395490978208643441922911764568643521036843006772421904710955923219312928880694190475355404471016201402748029559723950090912852938621666021235272558827668224019216905270244724672825008840439612369680935968097624082419311447649402367855161559510132597086166836368557609438646284094648089893619050046554480677430132425012918401843485220166492928420878683810920222358302836874675074243389582987210865003361174396205931333964178017135759422047094610395596132840163921740965997965178400319013880218903215463279215117203966180954787404699013812114503122008167526215690897691423766170100686790213860474929145427173915868959390729188916619380276510119836638147030370030807071211695229380518002657054813305925986139704111616250212262792802954841972388585952770451117679123615393339256985855687978594186653302651691301422616675432959836214841612291344493321634793127037044487966233884351934554655766085184825960079867283993505036888884047477584206756660329304893675702859640816928235290426737074014621382095073340472864389775187267064930150713568465027181516436980221317050023922084176165719736883419323719653138150922676630660451787801346954709255610890165406760490988664579113676825266775188745538551556236884487130966097747096973959568024968436261416723207846372952363291812369688487307302432018494944834997875750212353094367503234804097570010934575141705426910575848182364171919972476884442526774397850444651557818374179281715418101509725269725890898971103797405565527502939185008337899475861347411179852486690245975921707925054425430961066614091212263425238620382722234695798582454671899002683851695720936378144973593905532020618377434123706562622754009424474411987349576767004835268354288655852825000039681991741030802606196589493768121416745351237505821315120659171964039613597226515584933904350739976781263464182131190507728694051468483948160904356438530368029045912822781940981456878787708812592524510460629111205145626614891124924777388085307672910091395582915971504468086534988491408844680196036039395759693660249227772232104956995793143755491394057375370571736644335039689879670550140433782782538871118296809206884422457895572269646048557248687315327502417665735001317446757313138274870190754922125101005639283528120335322370053135041586521634660843120608863795594562963874684021639973084761158268455771934455682301862579544417336988292775808598093211191705097642343212322395501976281399563335561555555524047108615219693480293397283935278458251879364779481083987165325128537560070463397917683994432709225421798203127345147886449466619229720763978778858986599046055692898879373171677041291840895842929786849606306340581582356633556653747066285735442136560721370965305867443051426248434115188788151327786129271325294060087239132900741640425602903806080163981789718693878612905343855151879860720864688847722910161524971642126820687103392217870010306318765039875342108764353827110373788038187074638)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [305885979580639835958940672,114094019585,305894981663805400258057218,113020539907,110873252868,295005647186089369313842181,309522645737434884140307464,2466199027616526871086307972106,2535607095586795566837647447052,3451289533056715079005138683976965460926070271498517902590701841847310,34831632655246777521168,3773395996563080669823899800594,696981373615926283982748220930853237167123,2466271563903663596975080739860,189424401348636873194902144500269454362,680645824944624516937202231289189549872163,32470161148251430589481,379620269776376397172642858,19959772940113096557003625862894637,23909826915584906826799,297423793991242611088888880,33649779844097590301746,35420667275173707650100,36601258895891119215670,23909718829193849738296,83086161844304760257265753474571834427,34684040540910610682941,33059484033738884518975,680641837828594145062787109152332346168389,23041728536384761322409794609124422,32321614270791040504905,3763491271455481050852513190987,696981373615698460698393135481845781009485,285338963446067922303620175,37191554706249824998481,3773395996563116707419159270485,3763492480676610709047746139222,32026394321216353145944,37486702611429177889882,470287197922664710911759452,459410703171527897864082526,22717170333583424789525594193957983,252571493743627527547370546258772759649,3451282950235016760071545782109499948731105919869178988327665912419426,28558900523671824005096054224491619,3451268142502051407217415442594518429962514577528827272100821708215397,421299188677949225248810926797296556979563634204967527525588571238,421295371636105819554726877869690729261694834924918742930558981224,421297380308646178977618911864024922118271857546265245869004461161,421294166408064674394834745079254059254386943730527356307381326954,3451269786801282577623359746183098434112527711506632547546858687206507,3451282950837741147271696985936558892916567573393557616185765476078700,421294166064743763950674358500353375408294711203672988910151963758,3451251684443052472489303738471666949024012311755723909170083706868847,28272909926679752667625111043323394650735266176167529933601214884108735600,421299188236590514229315256915527097322250295650690474218491909233,3451282952243910015712928893922710657924822470386170655571697132803186,3451282950235016760078853513314497479428882889684229553845080555426932,3763492480381408751883483223158,188758245818256041771140290495912907896,30108185147923100734585,32174472685761461818490,27451601799733551109243,34535655966782998516860,33945143970446965806205,34535655966783267247230,34535655962384952005759,29517817271173190390912,29517817271175069602946,29517817253581004346499,30108185147923906335876,309522645737445879256585349,31436639013189729227910,406215605132538870822868103,360275537912893099765470344,336094069753274360757032073,336094070185633119124133002,309522350535479910311269515,324003336069786156507731084,372364058473490014717514893,379621450313938522672108686,301051014243997462827766927,297422908529495076428682384,1267801729533547841065361478801,3763491271455336935668464653458,3763491271455481050856539722899,3109856503562975099229216085140,696981374102595161235098419262847787504789,493257378863210619048629399,4278468280955347790035913348248,115168220315,113023030428,104430539933,105503954078,105504937119,475123491568991181428036769,106578023586,109798921381,421296175105139923132779300938345742632830542451657059048094602407,421296175105139923132779300938345742632830540385621722792624821416,421296175105139923132779300938345742632839006260559934759405261993,421296175105139923132779300938345742632830538467016067804882637994,421296175105139923132779300938345742632830541566213343510036124843,421296175105139923132779300938345742632830541861361248689388950700,421296175105139923132779300938345742662555611832507134502857774253,421296175105139923132779300938345742632830538467016151370988164270,3451258267264922433913340594460963241001205744542964109684724292555952,3451291178561272391228426400501085957267177351152814614476200304612530,421296175105139923132779300938345742632830538467016105191499797684,3451258266461306250303728033286928324621822317863358581133704367609013,421297380553890367961894071158756122358411571392799091353912775862,421298987491934626952169613120848463521014093595792874146748077239,3451258266461306250303728033286928323648147809808603725795136813929657,30255578934535570724026,34682797512225863111867,51427510458053834214801379060387355292755731465032171906831550,51427510458053834214801383048882639031649416993411242799305921,3451241805188112464999652802039374363393625161482257436042446362285253,421295371636105819554726877869690729261708136355561460824361833673,3451241809004712925745431211708993104168220753280540413935865671095499,2476148492572930182314990343373,4576066273292424399,1897349297215934653567122881801923579999269632421173621347767448514091159709553872,3486308759976618438091416278225,2416739461273719753907621893332,35569592490168375710935,3451241805188112464999652712836393569271132595339384345444602291852507,2436525944407211570107343934684,411048357058066173695497438,37191878778482661954784,2535592580064181918812093322465,277153449070441320806481346283101099236,77103986340849304360926145442464535781,1257869190129599562512445379814,167497819305010603394005205443912570088,84415389364680805606876328701983331562,279811905220486822755186768686405522668,24015403004543045831202720606360813,421294166408064675490960973077431247907150568267739621049330734318,24339961177118137820708011818652913,71783180135054858235495241966531974389,2416745504574418062178744145142,460609592719251970575701239,10385831797359241744817104956593405,2535534550296548722721964987646,279289906678997778231399680,421294166408073653860894506146783502693999152573400122356925371649,392916535835196397548016898,421294165672377009887652962610865531008671474662519272423094654216,163513705180270131314024230653755331849,23041728506159402222755218484008202,3060313513663706087305293993227,5174273840196140618334971227265175119138002188,82955900173,3060299007143878265346250642702,61149356139072222536005628373580256527,33649959783549092664593,27585225980556892053241344731944210,37783490024808610927892,27451601799733551273237,2535534551181992440460926031126,10304612989778907893548874961163544,309522350535433726526887193,309522645737421678457885978,95841588507,3060328028448395935792596391196,2535534551182082530049686672669,2535534550886862565077272663326,25476925075615843523729095710905631,3109858921414632362678089487648,357857391305911442713318690,421294166408064666721728130748997631946304169317407020057933813027,22717170368644487545956448611276068,32911838036754411623717,299849025210844260129281319,51428074509205073629915279445626221260459530390642452075549994,34831632655242214118700,19311062657428357257328349210711341,35126023839124121130288,309522645467170511610942769,3109856503562993133419739551027,1897368296895916639445051961535897342994842230891205870821400390199190072039740727,1897358345350518378864145380860701626379473123826291251048890161169575607807153464,168822178809387606603971444087015478586,3763492480381156550297638573373,337305357765055501694080318,79734543679,259947093583189105867265345,2535592586705766442870347633986,362693684952231313743910212,290175255524937218701301061,123626479682905264308842688850356737351,3060338901991577922423774582088,3050424501049752422387882267977,696981373615817302942164531988236096935243,3451292824869298659729964383150019638270190074479979388073374825485649,290175846667452899757823315,3109856503120091105275994412372,231611678348552996039287893967774807596765144846860656409399288209247287809371,34093618750726335108445,3451241805188112464999653069648316745761102859910876707835978573583710,28272909951365736015986538568525676395877273065488396978464960818489234786,24988522910625383073479552463050083,2535534551182010448260486436196,309521760167550372834743654,3423140386208716136,304682366206947704148235626,73112408130840983329384587631895942508,309521759915285021760066926,23041728536384761700718761183352175,188758245887610907264672341348112569713,3451282952444777271245302678365455919467467795703512209272378061919603,309521759573011450078991732,17525824341162468728607610947966327,25556767106472755577960190534161784,261155133526676654541411706,222466703393909317098968444,31288920883831541241214,233349840089919731243095423,304676020545159103629890945,2535609513438380730910772794754,696982703330798934589699265315005591983491,3451282953449015469184883077077917036543628911468907844810475207300488,24339485793635942417321298967958921,24339485792427016597706669793252746,2822654423304230979103673423243,3451268142502051416196881502355585959405954189737670144866871252260236,83086161844304760256977487909752542609,85080896432393560500852723380489983378,309522645683402684265076115,631635859755516942799583184777927449515414,3050435381382074904257051628951,696981374102783336583550101968689448752536,36749391391605303514521,305893801954896804196717979,32617194543530491057564,20771713137714582828477245588116894,421300192450265540038988517616716296781235945668561962636665591199,309522350427382521722148256,3451241805188112464999652534397760886036620379818551479752346773132706,2535609513438380704522493203875,3050406367162404153156858975652,3050387024349290319090063021477,3050387024349290319090063152551,36306507388855183971753,23041778062448813709110373809427882,23041728506159402168703226862933420,479958309151519384916858286,579285906007988436431581652728403278976458865303760303301979674040,1633506907816785257161012505379085090723260,38003146370543905904038880609934930414944398120385,302264220284781517201020354,28272653807186414736606928102436057955151026233477073532512996020206867907,2099763938661282206735015777733,31288416254140858668486,362686601186334227162305992,309522350373304133230171593,4413800345921787342,170161387176995477069626962895728022994,295005647204103770776638931,36749301299813494134229,28272909951363928210746612138497026006177354966826180634546558649089562072,309521760131528181208061401,24014927624686742370886763183379931,67797524626382444011397843746247808477,3367337155682124784364033807839,3451289534463104635785548216766451985997429031269361087298972932806113,2971226561680780267947893593570,34978125583382422361571,27585225986602111447124855753577957,34387757689040325973478,288967806633961536579769831,33507541039267740267925912943695338,256314707251099346485908971,270830671523630291931272684,33060384707474399073773,24988770503469386293974805406062063,1897362868810382400924226854866299353127552213317400000624640983016977077187286512,3451289536471458372164544282985921377247447203038868122123763436131825,76513318386,2535534551182010454859166815733,37634835091749663348217,2060165573882382757501375616506,251485055405562098671293947,2335903542413024123474825895943405363140095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 149069517721641667841876747520215058368172612513180417478453120954399109403055248379156899078474975543964513015113636175858965639513879316420224993275208171679913290290317941520106872487896075922435656595118318461383613818945107616013045703720426132427770094692811670417500725413113134567587807713567768736156407836014962093322357388847264927247606332791357945165950346659414349092414012372212965121252159659038896561749587013669949634467944744421477280633148350160764857753528863614023919697031252078060874100351232899294261631826803278091129904323502557416015907366937042779315228920069899797304422916713472626816602144660138054977103322120201177050707936262821829087711047698890028989413711113711023047116882609794942378680887652859590196436952319387098864892241607606872563343111434755958823519535927997531454099133400275790369378554829045487714027642315095293040596749825674810702744655813997980019777910475423245627820982679026625395187373199345844515612079971988538660127450107662786779754181343296689353742845564606164330039868576604292496437514145401931861536839820491187496134161741377717618802728648631838479725220708603787658517204934077739156975048556823533925653947917828861046303540457271694054762275457312355896352192821533906608300745405920968511927019087107840237677436666851975282547485844292018370464226918970123875370103539731104746020198031380181758605082956643735132200851988125231246755511144151140056355136694080171305617820999122009502936409777293890249908874492043643579900069802182849097745103236576667824210763355716667974066740247496214275280578903705488315107388396691262748148686658957622636745012509977374277930566031335978903254550662960125262041603220928674347564946369110006506127698663535827574648580204536272007459208994150959860201349921366199501869157541944177915276728013978971287633916312849607260959739766397308735674946986092765069052971051987309110274500284352921537293310706817983889333982854861689886162875958213457084661666226436150686369145420179092596902204600925312607737131661245797398685175066160719409740981317864888844435650916569319509392262140009784978503547669656763644854063488486209436709890257070098183509541135000936394932683874657954667208116962112135541911702358604290227311297645295425632077152736469297771162246687311219152515194347740848911933031983797897308339237561324914848753839959232716485481218183043111844137973969982894225467603529883960372259568772925829850717287663298741879080991352265242668023151283164576996986751581331343565730680340170373446480214247984160439412802900293907458668758953941750304260637656725034739293149844971239341359657924162591463578655999552253371790865340766156412716196697282372469856156646602349483672126385925797464994323039056459133288388560016426485145564530343645331863658470663324465513212144445427338087363013991463198542400368485742222417101957255254358759946910216614611320868890190735150741108925580581856396938942592021712601678062779854143157481219130289743035903632087835464158810274980070918227877729139619657520236422308182946604812562380575256607443384676099181739072676829411235513309817249034859861568740295696976175674557730941574572402284053688599947338380195116725260172598068368347475741838170670913209149341625133323810871866168155585496893892136953197785548159092281984391723482489611032520405636577179180545712042372444501148043547201908175472843896595658719327515076980976577384031478434387620477748961220055259359603003948414633954280410098310685801868402206912845827396245011438056685071719578659322159381559816106986121452160224468189470586263992226269820888445544045292847496966771686873575087337901046320227934610083008065768517509006884172207753849314258276279114149216788830204916888200727643830460307429556144049336869349655716909043406419913398860740877781558100155233123260292544121620660472411837000913610118224080368485768977313869188084599097363142878350377881814084353271138486622045651422631972889020970705244804288239190026186133061137651370757539680899335869314070356744189271445943599931089992304962)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [33797822254624552359426,276871759909884328860096003,34387757706632512017924,299847400960540079474611718,362693684952237913229596168,231608917326410988830429000688271604752905139712126224838647391534822336665097,5709682301696517132684382637595283649372755471,37192960029470452225553,3050406367162404153155515979282,33945143977044304172569,680645826161727554313344410589044968658461,51427510458053834214801386371952628479428595072396651375007262,421295974385021926364120032055978885635135033407642948268190504480,37783417916627104863777,37783417958408547636770,31436639006588096058917,421294166358997873573691287751038410353841089196592177118643656230,302264220284781502705276455,276872497851709278186280489,459410703171527889005483564,3451282950636751259163671937980234431722871735435524772442607786563117,3451282952444556558955035997964941785606679663273003140448249726277170,251485055405562098671162931,2436495720228649453464509322804,1267801730861713414372449490485,3367348035571725408464978875958,4090276000014495575089557378615,231611678213728577122166016979802461699546453920119394144758880955731819796024,3050387024349236258299932612153,23122858178429835316226752189699642,10304612958345950833597208045688379,23041778053986333224013949181924924,33831970449157917228006705197618749,23041778062452503310179474363815486,10304395080899036516592431984481856,421300393660803059048978703993833458388193863377267604367201965633,20608176124192823071773857920718402,15091123008167146522075523541243459,25070296340730316931745904729921092,10142205168611741242949953351456325,19960169089388443691848181800867398,85080734083947566003203784101304636999,85080734083962073113039159651401111112,500954137036049498684588010755249750545993,4639055953435535388672993800360205927404049994,696982703573979861394791368157268372231761,2535607095586705494857716995666,28485195987986680092243,2080014525801965732132583763304575209903700,461847149182795861154797142,281713808976377404467910232,3451250039541268560376673120520217583863245671105919966999334945199705,204719610611981313057817560680578192986,28272963879486593103872158113330696347925372864690921387777822342452778588,19797890041790804217986280237176417,34536502762275232355938,28272734695253939073185117069769112985257303331861996850132365636809954916,309521760131528175302448742,2416740668871193653455987447399,1065605694123323202886403400936096342299163153603368555,374785747035486605189781101,421295974237881393584289083500908587131231233614597976097700091502,308304569071606643158718063,37340209683300512241265,37783489987422799664756,2535609513438380704520614155893,421297380308682098668735002797771343631326733813110084637096318582,103776518815936970660737555431400543907329833080441,30911541116865416832086569659438714,23041778062448813961316353404704379,3050356800170584100455439963772,64474454409112587928727811650118030974,309522350535400734466938497,2436525943521749829174854391426,276871169560024181851690627,25556796855719767376612693149161094,10304424795087642664599623622661769,24339485790008722218605243905119882,2535609513880958484486842881675,305885979580635433348994700,231611678213731868733882425989008124966147353249065335562316270784005830252173,631635859755516942799583328910709858899598,11419337375486687477512401919047351423740778137,2258198499187486286597552510618,5709682301696517132684382194459074923416295068,275666375792860923899844254,275668145167014355499390623,291385954105731089848112802,2535592580064181927614629779107,2535609513290770771524779251365,1053714924651991962367140609291533174364189976364357288,304684285785520993186748073,25151445730569651220407800007071402,2436547711122496689609221281451,1911606725720009011841140233900,2535602259293131206179828700845,301050276284162521898817202,421294165672377009887652897265351670569618526351901489858745833139,2535607095586705494845100037813,231612340970130409393101050125247020700722941258008277523778079416406659471036,85080734143383198392956350007671035581,309522350535453511024809668,2535602251470702804853476202181,28272909933262775478458728482583256515832662777845019541984359775919314630,33058817384418149504711,2535534551182082527852274128749,2535609505025620492630135150446,6277772272711649684423996873079668104269126544788369545102,309522645521213707139389327,3763492480380958365525756188560,309522350535468915193943965,28272990841078765106165092311668538252846102704832288980318060953683793828,51427510458053834214801379060224739450496737543457153501992944,3451282952444556499090101966625178284542239597320581793318808614508530,19473421015406978902928027141543924,271415982113798172360654334182142227029728702969667035002820502253321704544255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 366785289909269372212898326690069498551919799533320030513134542150331434969468444993597297399497626070287955453639250133934991515431746012950016312153092041969332454837535598449645656256076183607336148871792137911870619122323766302406515528473185506702833951096127945192918712062263132988216840302163541024700254749204334279120857916211387002056907238971918620845630709465007845148388198303646438240283325041736450966386504731835999580872898383846797433481242287730753562397583695062517296116824832792551997982488948814476029917885840320679765430734124449475148789828385240652035070278440960685990948227554333644728815606299606758283990983113434341532945422167765207194143389115853584690697571551189632047422130128855846629407398929197218258276863100210422071060770858031016198655327141389452222887937620428931076839933286346820799619039820410201485476026164317009056811226307154075277991037096971469437682323261778085014792713199957057660222295886441974589014294841098896352486866581578742008960779589504348491149462851270258642739458641227203502591206328037941685490214371524698739707791559040637529976641994665855451368733442865046686953682877613521466775350134277358907251051944682334905744825453114258400241439287253047860340185869171259841047671939883382565177894669907389253167740474204381474763129632902395482556717502590558626025042755463526740749688933140160539686356652571935803137493755325619274996047160372918551143702355896128060395872550173273553271015104916013194046914881988351045530574795496882731675678774115301205794614729647742113314915260400627733790753031298707641540385377139411779984200955777869089973893237095538634633714368608618043887906081003329547766536937268257946810541595865339041612164098126612652406296031024596151000833144416903039614280126084285443693774724502383991428025575031774006031109409927708260915218857314059145175551606039637960147006308007590740967043622783783837332751455935580674477579024118509407330714076569606525277415148594240793080789692033001969653120645963548226128321597272664916366316270578133752372675980837017870697820700153732664079392850937653576179700451732610293322032409403391402191861779718819050448423343608829811921502455919465267421807737174091644156296741283925948184213635245092301320673042697295521617644955700389503566123323927465466682686852618279616728260583947783072207056531751133615308229019790057861740224841070144319641588852419442146792188224364396562129148088051752948126004946441747747010483435616016179160922362892438188745954346688325214633356841070020731479119619937622002996733049262656197575845687200706429537643437101007184410712484086626036457839443024834496992418978645432742183259999970205288310930808628678289603925879244277479877317070975063537839353504832779227890959464193058720298585227555091423511215948962063396092921847445253921589603399122419550232000773737845602689435597268159607759318158008304100233098825684855644159262172035391538111492636430416463076423255243235640921802136033596968917284421586404955860419831604858840204687661415447094360631607187867249526867288357613185063993742809765958624495549082813405968501228853315942784588355598301020959521464319647278900305321967876529576008990725013426518281218811600206748564204862932894361829644735001384865365362503929673824339725)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [231612341010570329393827009817247543331252387268463994157588938138062074845249,3451282952444777271246398804593454096656120559330558178731144510347415,231611346889455781843026164972120789718355716246735516005005236309834360330409,28272909933261770970469721904345969118112479753827526296729125048432892076,766329623133746299368163631263743928827263765063243977,231611457425256865626553503389867816850151500864227922794736989226648367700173,3367314186239072009213235206350,3070244840157428127488770414799,307093872184388361979369682,256319723558434733344594131,301050571432061099081242836,3050406367162458202950262364374,3109815400085126236027799640282,3050387024349236269293706844384,2773169452988929417928004311269,636164069098724633011504009991365811952095589464164457426238915726549334251988351594814560140411600935157,19148912316906225125729595191335160,3451289536070140759750019300943687853202797677721451299709935166593325,1897340249633679401720973244890593345532684981287230157220932753197180536058157360,4326807392415580442644604932015916781889427762,23204007592449162097017086804531507,128627310138254399668458335252754284172585120602420,2080014525801965701904715870424972638722359,38874464198330635884283248535900967383034868886534364801108873696120707394,22555000228333510446151441266055497,233349692191672781339007308,3451289534262163820468308995886503700986133254733824584966318974736717,2436499347153718307328715692366,1257864358263297914518566246735,1911606725719918937649300937040,28272990846015278778128710438133445800518154219780496577218800543729621329,1897366488086166666122997964124594943458401244407657290049141833366331042401524063,22717170368644487329777069427562848,3451289535869150904574376245392273924871704366629243339600576218306970,3451289533458449506252401664288181542022802047171247088879518411037092,8544983083797515186810552096459401330315236395463554492427465900621910919618020308281942728415684,3451289533458449506252401664288181542266240494529061191080595170433485,1043088257780195174810345226938948153084822626829425754960665708226765943554598969582115789280,168573240758113587850862359701784152375967094123776611707926250615161217062600884224363583556923865671081638173387290689789041151]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 649003080069078483566965590779077958603129285450618893226143120370590527884036009694839315163756056110570027071405402774078108584562209142522659400342275835607606906949279425594108524320660389440479410173956542287324146616561336218704542903828719524371196209245580503900074064077683030343715770660500461475035441438409006368639506570210722196840723794188515559762946240058475233509669149746161568669553780603380788577038893360004076476923595033026952723915250533145752043602158964034115514774867083306228432540863012116161176941348289231302652030197300374229153909783931561680597761040688262054210625715092284542009625250963165695332516852692851049416150048522426411125000841732793252385771736898044552324112501749860831568632389774786517444166991779105926283446260262550389031887174937935549265692787029130602207427118575304999348084476866176783052752417915033149790118869062419551850791610194340989216737993506806583127760026401456562596672942421592295002895676760915625803065711733422202159023582114033661608116379399381790241190983886260022944037290115399459981585758382452985248203200417326173873826935419069726526386686773442392428969737341513288832994855285940850781434665240438009539581512629943285582592120816754283330640438418113543410008040679307649657599198389510928951786177858331973924799297703020207556227263788014301136540306359495481576198641756482777943010503752137807922086860612518998617137992419082821977173180424250311686499622139381118221316414643090412596670181301100359658176187898602474155003004400042943157069656039015803543789146681449318596322239222211639201065814165597640086527740005453006720834870698348698603651147754522649565895128075637943247763654662715203726318315792763371195923174482965169502330261384352907030553338787002123095309793205270232013201900806114148206416650168826082861870662711334018224537080435957310108399930384416880395862433452960180514452778999994231272599732182793072023721815980296032275953379339024936801909781600858000296431008261889319100863369737410590019092603802724362077725079777588298506201604297158399116429920861321535068051052475056461630594099090783593611472803175570363805670942117845764445841554585986252709638386357681875895964546156980347144872298835492598461832274506963079029952445574949960414163514582825288439872284318709878432637917372130492817436653139924501856207366097321867025056521005667507109041258753669275898679158962601591851804869795310510219806471569143858215469349561555860043869458768957555117357814800382834615739255125518941370556829199477792337000277743016665487035071835392270050702500792436179780464115577750626911658911062069772298446018363853498298338907428188290508205600683296473567261721995100057332147102323971535651608801676886900617884131039213900488275538066184905952636064873938252816495134182313901868735664868701890745877104879590765772997211215455991353551212191861347621269989209910913805445912879690320970606)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3451286241846733169080751534589972673064349763453573282346205744896568,2822606057120726298712267987513,696982703330798934589404045295049543490107,1897340247535481109138361892667070864275512460529085440507036471175201844568922762,5244130920926471817072622087322579527088003041321405933060526285396619,5500250414264402895121958730649266018487555991923984670760008527288972,5338490734261499056353956640127148234445733125388741235873386865793677,5244130920926471817072622087322579527088003119909849232189524229921422,5298050814260773096661956117496618788435277408754930377151731450419855,5351970707595074376251290147670658049782551619011568222984940726393488,1897340247535481109138361892667070864275534241259024411752611130089860395067120273,11882470961142068661125620249664839907119648771199295853897681757407605108290298299063300780071571,56377825827973983312538,51428221664703630004113937382223857780084754856323834415323827,295006385145924310243318452,183777976978065778931407541,290168910709783553533024951,231610021632786421586002070136874080650753136846834088725928451508715668380344,299840317266700586930936506,305886717522460378378934971,411048357058066157857315517,61151384419650298246720495578549459652,217629080518937895750245061,631625222361400860412625312357990850501318,5174273821584839267129660755574919706605918919,5709682301696517112872505862614483629014391498,25476925075620418874800293379218123,93718038471442483382766093122759727820,297429254335577019732662989,2466273990020326920764349258446,664292329748109851069134687919590429301456,411052931922660649335397073,3367314185206000234111855008466,309522645683327902709422803,23041778053986333115929757148322516,64474454409112587928980013229250779863,1385311792256084123599470803603814926570919511792961459362970192859805233498992947099372559082,309522645611279106643565291,3763492480381300654490329717484,2456330566888990515666221800176,2535534551182010448262097050361,3451292827079328961948065262761125993484130554471155780876492621126398,170161873875532513116779093466077174538,22717170333583424789534391629159179,167502930630754755721655959489313643278,270825949157147413696125711,299836036667074845833730832,299840169314346648615557905,1897340247535508072376641127550737756914610254767183073683622136685389550850054934,304675872592813961407404824,3451292827078838470585345171987681568734318853406691880824200399592226,270825949643542771864476452,680645826161727560357973508662190842190629,15543011307810661246061460624728644520144998033082836325713871375790492328273083833126,421299188113898074009395812901564427424952351556446227890892086085,231610242596568550948617237616807613547696047651397656356396891227888615856966,36749301304219057396551,36749301304219057396552,3050424501049752415786249100115,15416453767772203485967539201743703,745383383050193221646931476506358568601270472720423784,421297380602930216134503619346777788545228845293405362929743600559,12489930924367978582078125465343307333285485490,17485308737874579635812957186403978127207865267,2307781390870665064049204206516,301050276284162521898294197,297422908529473087269968822,853412746269677475722077393264614893861699694317008037935678283365217027415867381803993147463963611700159,85080734143368687593267697174912048065,2069085621009909318230795267792193962548166,4107678717906164680,270831410996936424983108556,309521760167611957566512077,275662536672268804435385294,92815345858700097090957999279483793893043492101073,418003157023619226344670362292687312398630125986872674006711835606,275657519067782373536701399,421299188113898074740235850887346364367907452024736218197466717149,112545796368651476070107927611857091663056260078560,28272990841076555272043256625310918709930307680918634714976995735824669665,252573441607734288093055238079165406180,252573441568105699873661650736127024103,252573928583635181723568270829062888424,257528356446190115055901674,127328348781803334721765243929602233744398489555786949078532846207261252899611450006215659,1339504275108472125648408396882977426873324,28272734678792665879399812994493263938905496106250998949764645496476670972,253235134185778002432712089364847139839]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 375383047397040541181070949429444888259348538486392909440066477533865453143459442313007386875186823647690255098492797104292212759045931847879944019104207732897077027846091165468294850822861598303855647191322791108143550404243125937904291237746267852466230986026331304494187777208425996548150741248126747063880726684880302969730941707587296904428997142861694119372863033254856559084798832253333802526865393732363120405358080192062922622640373655096880343287193346872168058432038347653341149947719892962971514838141671684744400952319504710850516745996466590616406377083729507190789167147870251713523852292035143864930788660975964939304366464324884515363449325881916465220887144712946711174732306612448453678275792082397421655824939250354878643134715459958208910205530919220377992901826504467721966805437191000147519403862755164013662278373602302752957210071286994111255884179424310604500531429107218865005535576024065464558167015318547014674395033282646751486416204091118754154289188964220645075982667533395140154325137180961511767360103956450334525336738732060398599838402233779340582471217760045109889607689666513972716522058029529648623960258014107109384532228971366920811340320262973997185757954713333942670776016621583856064275067453073577016546332390367631503761195504996225587190395439880244909000631852246322135741221733943264066354660244853682363836171464906953178011356027821796254656810597666530226239099463787214025650253393964120403626402679700765946689152448679774370495952126467541738236178158998155552890519756348227601649957960734527177478912766179165329191271838601444838385539551767548625441055540199063897029332085076903825826368172599418445203300104905050073834532423624602406841831152647378584088466804178703482021959177739651571972915996611457348783586633637419859789940518740473790561433937908339003426309493209235505105281080186134412368350744731803782610411782000660659785636582633590964445649940995294812030081061696497358548065782265655747467681261876825085997271333609641030550773483442034735864673661431815904861041682985295225510132407585313848755917295214009677412712831751093491633433655435119069148583190125658233798664516106998305348998088909009948572106682281099300957575382597226115913545462012567189380975912292150685543621311733232063071290751399860115648932178108465610644768982542109100506467974322887430190395444517698218578600154082979135398937535294413707083997253676551930038505922876801243644316103292970533722451990314542278481469574127619101372931776086891893732473401280934707031569732563426451138748072041390639267372109335247337575616483576337740190163422741413325561263795214445372536599441089157520250985868302780475362285587568971862880696505061054259680893407968284404225234408500936559256064724691539006474899182751488020548993302262828753253572908057802088997599798575558315715403680930211900895936973981007121902446596241125810660653190035553624102934462830009998867219622316940844634598406076531210355772729804423283988292174665295875558618696259179538252175013450738727284334681927133149387201918849036345072183607303571916316777788090641522674711149988936161877059677121670298946117021477272184445114257208)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [104176360628622738735605150544996935285852013466431644159381577405283735785711398404322090608387890218,573444106818396251561188303079848670776371019099128270696615714427821260679225588223626375916119701363822,37783526016212301487294,421300393930522274241375143064237353261288128436761530447514475765,51428123549059823576688946641440623532956285201000907519466743,2535534551181992440460657597691,28272909946425806840546115310638072893714557059775653496153115138519375107,28272882986481550979797904126042906666394721895626246176968994746453105962,28272990826268219459664642574183810731619928541402662476966528335760760123,418003157023619226344670362292687231268991711380190978217706691944,127330170241417263983935840286205465481201414267077479115957844594363711326998801987411338,127328713113756350714290761446664990794107180912000383741680776957829964822234243707870612,93546855033417257203232485104320643388398434459032,233350430385732287898361327,2535602251470738844647759027696,224886768011721136313114097,51427804789987323382592536280741594853508097196483498170293757,231610021632804523140517929907461374511629593801402892054364360575243575533054,421294165672377009887652929936446984744032621187679184008569069055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 34610756076478695371419830448004449097287130387002318893902244538044600838338197515201642798010360799530146118653226199420192989934117818895540487163219337042683096869426324548699936797323254207590332211238489580625637997696464433418497786788079115507916542929390577471857768490175906305901722772125488320470771109788700502922358881628326808518546083625126494118618562816859604373104462454925216117046673069135073495545519489678165791595742368249223226870684798219047036110810578772748330025210883453578328476472295954232715971183749500114475267003401173493848188230123822107210603512947132847659001624170517021323955802591944109176699128857387476915239029296832324084663887607436302464298268119232369792556063968121774103845077763537005371927164364985121875308773535271701406566953092347474005487414157374603982301596955739126731692631072870219983118230450554495974474880894492745955434814793167784216961869554916667354501320374187532311222873165263849933934049195885052266802449717930239556177974899421903202092698322701104433248816882591141929465505133526913756763768018799111244305726950765606633853405002656844619494197842343040045632876727324306603199808515300838158796079552097420464674902611692248957789275003108358041699741927236019850370389647999429892045007524596051183691223409696939701623631860931452591494611402244180689941284016408977969027510612562697998649730709874763097958744056029026129471674743854727834422704844890755632183204422504572360659769515197685112086352118404211600057242176251953330414135940575408946102537889546387073700508223884979719791922522300640251283489352771945237982401970236867382998580590630787175581312854979312904182441794198080816364683553927194101608223394292162352634806546229073657254136510126316497616804062797427070519628015859808735502430270151376224693371118252402565754568594132638465280312075296890394160146595052142586262663516324592610293802229718333572482292254606597555556576329295321917118280712661125426221875945548742644437542369614770308844883634914213564036491556239938712316459867410833775573287112602638340087005537569195368025357314246516420922662732464057562466274492415522264145029262470338508791541516954550174553101581798591969901604478315595902729695694837354438190770098089672302008399837996601430522912468833065483493601988039005817680052164864339509589921612759094841363447718149150678809446626806099285730551276461695485862107057068538220922180655532966745925026085085260103368488560781347195466722107699373829277802584616161619413375548960628743353068891102342275428282201516449415797272173373829462670177986272406968371468197185946372042705947727073640657107387470497208192490890434463269454363052656012387810090697690750424106182415459359792454907340248212511702386778692502268137385604879257870608143610235806116160091273880374845904695938871491506378723136580736320130151771996)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28272572915821653909964477623080029877063615687515408305066585986492702209,309522645611336289839160834,28485105777428551966215,28272909931617471788321209951037176007312097907117098561745551118157389322,51428221628778823632292345475588631828293981020916270559567371,51428221679669406770382383264629590467099492977600583655398924,51428221643751542531338113146855832018264121486536385479220749,51428221661710474650860248205742711242681807232068484567309838,305885979580635435764915727,28485069849815329578512,27451998048305802026513,372356974671531139325009426,259946208121448173377920531,309521760167592156693437972,3451292827882724460220789848404961645571053835547232342274642243657237,421300393930582148675300924505280049873182474983195741462645874198,309513494891216874286915095,2812717047605735539791866273304,1257864354426267012416873897497,28272990846016885421841036670081234595824943810122747238630637425923104282,1881891329073755308344841182747,3451292825472194758259844064231422208368499334339109786978755621592604,10385831759876785952599403114962461,10385851615280202633383372511419934,71786750255154611560057517348058439199,253908023169185266345754480522927447584,1393962081968589779969775624883709890108961,169105443390635268994076025830543814278675236269256555271641891534810459069950208933830178,128627310138182612593645093906624390137673543360035,3451282951440391968695556568070035284350614268004441551206118014754341,10304702135972683325216325318254119,231608916935483533830366441975960798861756891505164449300078621145941202476585,64474454399206649762949675171860749867,1677063053379229767276344786160185313631789,12716840897048674162061175603637321201886232112601519062424508960605924778529223383975605987122734,2535592580064181927614629715552,10884026937243897532069148304969246812118621802,3763492480381300689674701807212,252571494337836328109992096744411668081,1552348742315511982673483350053383935948791393271916175534852847618261679158802988527979273854,303476687338749369458040447,307100217990371337154731721,307102579966246306396511978,28883300218163141336404689796865818,36602447800010035339035,301058835699517911549026076,309522645611318701143826206,299846662153944840078630702,307103760557867023808077615,1267801731894731082500184088369,301051014171944261736046400,307093724232047617803329345,19797979183146072394007623774641986,290164629966042624360226633,25070296340731054747410672606912331,2941451927078907481282826215247,309522350535431527503634259,3109852884902137712962876284756,51428123549059823487475074817572279225135143347787224400699274,421299188236590506921584051917996399545280480600124956803848904592,6277772272711649684423996873079671736359391953226193346449,159522613688678429739258135161049980819,3451292826878216507133172199408174570625940165820804908389177395945364,22717259503954093552173531802115990,217632033277260507711709079,25477222246514202538200337923612569,210375524880676382836039579,207957673241447123949756316,3451282952444556499090101966630624131641000111842392903914466141183905,28272748158765999454719710327777750994078333065800887990130655772420251573,10142205174656370341023099225153463,276871759909884330202275768,34978125583383227965369,1990845768713845480738013847482,252573441568004149662002061321442336700,680645826161727560357973454610199220723645,2971186666981141018193452113854,51427902869701938799479471215600369580612702249353629961985983,10884026937243897532080031589239174628882161602,3451269784992594452636633304181210511400465270335455327976529708621775,1897355630148251137469008061802785743891537993393039194371574023153488608325705683,2456349908668744331059198173140,421294165672377009887652968052724945781856633493225265903713558488,127329805894660955512486260877298057113224341634134372962382074166114200863867017389580272,1633520203991243092319847142150470298935285,231612340848769501531877370361309871750647440935208365202614712266392509259775]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5848239496534611016636378231143829266454644761255829862030895635728477868989021412244371190897230162274831682796443436531438529412245370806544216772608550677444826494676499004234513203867253298783566711524056275339275810260126162256768283871696817246970228177368822378544455606960175986662706146043038689906494223732706158919174393263063788140115255543299032327460254688081586584437896284843412320326716711731521001291467451272223250483749601141383436121373276050626409635882009518690389108890529241362345468771741320445723879078029628651667484794377686822238158202018077472254643149729572343029221300967196267141401088455698291718429127368748688124114315567662832695618552899289999863350447752350525347535942061890964241458305446354270952605563633057873463447340535783940287880347531541247620233412959642179559567968567900700255721968662008852746579496244290226060197394333637269352035070740238970154009260439623378237755265793472649588895700809332460179400520385943088936660999604007680947150150983405714942289481153025141500819960408794874375246279073238408283956193578927482254556638864234792262002606136406798732212961646217823913259793254262057244213266423345387699594520685156656995129052688919561379435742203251793059069292696848709154660520492127568728323288219017605260342688529436483742769724296591253059913227939046861550272301817261641039871017511412344678427574648869702535756283500758547104810287096600356777821081719331339503158534927700471242099531692004359315563577182543286289284915388786153777403444429406209441697819238081107411963739624796249308127232412110979222715753392809578822886953519881017898860698219590640811057229336109102200442302656436405689706257562020090790024615666757904268462203582501779569901366612384008200699079620670086515653872309434006395070536875368250809530299533984734579217322045421319749078028836147219067820422275530712506513166928860677781849204672100333713575263475072886488260341020954347825987112913846600283236219284425117038200448739837148363429540217690570709730887145404948249418527104611679497843459887285343459526172236764596829463627662649595926276251996840341237529313573251549212517750247044720482522736824191845104387303582039864898458377469597452740964788239384726151000093673623332080906690001981472884632420569084224623100216015303156962196046339600529125460608289506975574243778407067993206744243959410219850097403298628523592614453126651749240364342960218326638592059942438482219874945031964013444164402651578508091983952374741945315046899475883070357017132784254221928758661265938676547521852989270548327880451051466370834913351298424427043751461097076353488701973139027868802559410744845042075113443178472643383241953437098747493266510911945823175259943066002445240169025563226442544821495767443582774755519690902572322509445535717743081491999102877803587612813448666944273259968909791493115568514737148153062144646085397577602922022700082476155624318370271318271808781618250855485244538121092137601037456839368529840667966244396112798085829241782093851561834357087070653641338751406063438116901004683405485973525644878052329939422158643999303368912319702206960780980249385497534400641348611873502272917419005988671515700100329051076928271756044821770516798903835786578678123857)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [259947093583189105867464723,309521760131525973862293646,3367348036162021218834153349263,28272909951363928210686747204465691688523389257560559500096955176549523615,309522645665350890280362144,421300192450265541135114745614893485433999570205774227378615001249,275656339322847180016230562,696981374102783342633197723359360650715299,81756933848534357692519516704634183847,15416473547005324375427447540621484,27451998048305802551471,15543011307810661246061460624728644520144462815212029945156663248917588662756619460785,1238062155109366094078000537785,301050276302181319259103420,275661652922010084656324799,3783299521305122770050939986112,290168762757412023031865537,3451292827078838470585345171987681568653189214992085199128411394449610,28272909938199691007559997043196944085266917134438508729955324451632357582,256314706512429849202958543,165507384894864844945265952432606912747,2535592580064181918811824890099,127329805991010831143992262151946413014290544495370877485866018763296925430912211900866819,25070019022813980751505098938032470,28272909933261770970469721173505931127677514629165298288927478240875815258,2535534550296548722723575603556,309522645683363088960823655,23041778061239888141703923252994409,170161874024088945641483228468768186735,1897361963742879100149366709743031540108466130755517166337494128385728859536793986,84415389364680805607074517873792262533,664272391165903886100738620193052010520968,3451241805188112464999652534397760885306433824626840107474190925832585,37634672962157171810699,162183016791570212783332261956053377420,61149518437970387446862592061469237645,6277772272711649684423996467342344348407170721238200787422,270830672514492581113635296,2069076316738061162920179743891668497998305,3819448341754454499,180782877922809766273437100696511193572,309522350535479910310224357,5174099594354032917807671943572576848312836583,307104351142116666948198888,10385831787681637027841510403777001,373576821215865376798581226,3451289534462785783914270586501907849330261635804041696151346927804911,309522350373323932762284529,23041728506160583048569716004266482,37191986864873718850036,1328614575402259205255085142789941920670197,421297380308682101592139690873150731255244042174583794456069054966,297423793991242609478181367,51428270668631746612805477218886954990339303104570010949820925,20122458122723832356467950903632383]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 175302112159195466824055215934426449628654878838537978583806039746458159610780036985546623686652747344556022716388292456335914781059626718921861310859324215497175817702645796005759959371810000261404422388963912312218565345564822617308761794034094226040571606452619501222270822869787552137679177883469490625290579315451063553777898810147753439645200516328963060247701343534226156694483840746930239784975818249480616763277545249515846398414471057687357210038797284533628328736053757023408948520732267533327691934861219809725134407020762622326337743179416257635819422723584003076993989989817482528896345505525177597076298619985562948464852984177902889632206205645022885343804384271461249239634465288671293160127254974707532686366155267794053113927481230959543384101619303855140450516721320907025905492697251455291153318836347334779277490741886897150879912627225618674838054658242389137476297089307938155430694814960956134039093464414362317281510126813886796147469265045527388392420886384138274392710417279214729148001041590725369814450948855723253269260551761922105324125225284819303837790635923916818943228842370855010008577401657457444389514518731679674809626938042541691861664203899274566430370335476942304379253200654079899114638508433306050323523944440029073289308846078882741879828888290590123805551634471273738302131955545200198938622427751726284745323975741376983963051118759701870778337300143760987596421507463912591462142337630645710588044036079801923481306740412649471873652647036405424427468765249902381994820113915983605736879695243874981087002237325581509195100472936336618018237271959170951476383636451981027515833535230440044919239559657318623944492910769856649308999080142183227250817532099152955417264338679016853561732671141491976189290074918176922007557002466790023141375824417985798283539485812536079206657097819741299377975198466210165312233026199963698228492715367836857485954914538204050684705417992750874441890744315148112476532042346529472092909388456159950581176874118644586728970444686384043901902295301759084714009057305472137043423267731257446213429632130759334637109468292612515901709950710180644655058005773382217899351244148269625804178517139485847829210996889304277843799919847938067603320032854499636982107382078317812599881275633664907262801464322379839472469052310837068317557993343183534591817760724959487969316437770927453250528918549326312580083426200374921156690931860059762783144141824423790581041248044561232379141802201524877398456531382504177325544952396773376823625758757497879179755023712312570504612468318466012150948791051335115815284707350130205899280207836736058537678290857126395847734945628887000197821830212357041929409906918910738818674872070804350089424991459710507728987012607083090428772360561164628853318021831699814228832939607687182595587797395027493805072085746297827086077079545829660675347519207999839021611383408015656332497251257763575526141099651626289557626397005874685427617615376898929122354949569665938564915577293826779876662589763875643032468047818267032413148647494733128042321297278753260101656174924609712555656)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2456354751309061566943063712256,20771574415885778351016849696006657,379619974628471217819820546,421300393930522274241375143064237758909476571446084208532134994435,85080734143383199721626390246577938949,28272896466455085422373335660702583203386748031588151253606951150035051014,23285474029140240721545706242744842,231611346889465656277029368202148771715345025850148032652475191847166359282187,308304569089632041884656140,2535602259293077156387230491149,309522645737386494085800462,38482632058008479654696631978908510981423282022285136119115055860496934029142989911327230091089813967694836408868,279289906697023172663288363,421300393734383808424874852676117375492959082259148000506351100466,4103816290599479792122311665905450514641461814,309521760167556972321350200,37783417923224175551034,259947536305046874896704059,3451282950034149501546016644413066176538375371698541522540110017372734,309522350283232149005574719,279290349400862145136534081,421297581175853815019120270934819139239995306944835554075034427976,27585225986601521151314490605478473,2535592580064145890015074361932,2535592580064145890014805926477,1355848463355920025909220346250006740279887,3451282949029053022284970499322282896446191224703799711748869059420762,51428270755444578717870120849508296953991254532654285250798204,28272990839432457055301828120521576355509434762996265552252614766677107333,15543241090886109706253923327800553894039405478454403297001166229881709959647964603016,309522645665315703492354697,85080734083962077540257695559714480780,128620753207340805412839218417745091397708449587858,309521760077513567076328084,2535592580064181927607917912810,28272990839433260254511952780345777913068154502048913400761073695617622834,85080734143383199721572292067951682408,6277772272711649684423996791950029689662444855599655986046,85080896155065975120181635654026568577,421300394028676829067484079886096665343489277472916322031636489090,231612340956635625514418853787115949345905341835291131934085451299134194492292,231612119763675845917393450307040985403765973588519925742755991982906201252851,421299992196011209493806257573713618844394870983831436987974198265,1897340247535508072376641152115565933320093322502573410505298199406527016365630463]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2321774163056463987323726664843708542345832299682521694592413106328560412141140242911820324721619063699702605861992992599338997106398231353690880313192428150600142717842517972832586110481808810824315550471176508835255253448271666074617508908921412518522611023470782439933871341941831837705363245936667895900302317367963398322242850309398710218650944770683575064163088521949120382565820243532282719217697883170441257309846885338673756577862458213150916438284285270132705798797259524561333914515730755453456495481754713601814350792995054311015929991055542136941869706634641463136655109508839575158550787011368127903889556237717380373713439088780833312512817021025412320572275385529550977956589134240342278470026471612169344065276234539121301560422826173821168573622356528978058702467714576313592506738605693354888480147152274681008817556543072992844899571460465165185340874437290524127064330285528118411334120841084247664040662229989362174500077242603689467095369285212212183533381463042929337931140539232990542945353103873163379891190749169440185974202588371441233978488307437700374152474873487428975211235758745065295161218410890340241176649155084806293740304315832941336130547149444807450196288368701422413866149872957349159228464022850838710806795023778255525309356624861787786045173323233319886965732779999110171642806509929783334394057048497579667550176301228407585104071944924614098016740867966150463151520126081957664610441038469933576256374115333342793120758049199093236253654703758267238256974145001855143616686493399124487460564979563446284924687007137562189636020613989712395784738995259459112759826114102431569387468169739399342079697328818730827843875947440865289443206955511415682490056995560654914193822549330075931990662881205961184417127165452958153938358504425056677429284526653639345271902979731103628287954556939493668058268037077469597831911854443983745392976231117100416250674313590957811261529564041837943766612456481891558088360208012024631969158519639604225943586098736025654041130202140470510624891171066211007258615068816102487921416885290489916978114856347992944006520710688545837756528118674004247566951870329089443525480188575877242226982610506543543196808379926464241076701381894879947556273005630930738743899682741692165020018521197704716918914196745025221162317248655275846298498392440522603343503828594123364795618875043894473458213382450477824269461932639470660428561588169231405680103876758072098677035935111399898424138360412611662753000443035834476657510165875151299702464676983624422181331012134678429437733547347768502423236277427169771326519270399952476807352490499825938249134434361884656562431433824508264030023551180953915404309226325072964753845486750776809740291930221724514752262535341180823991964900465585937698603806325248577454068861984825085070491186707003762283065577752774702275473435202078687257194795687369054425021420657730592669679075556320845727179881831558683052473666470675659010818408857195609582365720043012096424312230242391542743260)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28272963838339336659838067664433714038545651072785940495038641158283502603,17243261658828940412797231107511706280783548135595620506215785729247742105991883826196,51428221643751542531338113146855782486150127429391889409680409,3109858920971676286937010709532,6277772272711649684423996467342344348407170692650898465821,277154422952923298767151708064971564272,10385831774383895787981550281204978,766329623133746299368163631263743928827263765063116038,309522350535433719815775495,51428221664703630004113937382223808247970760799179338345784584,51428123549059823487475074816517475036346884131613419995309567]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 36683749177387758812168555247513682771065960727004759581322091382492426533232291713361112151200268140455635851434095536786283510294521519605566748064004509551818368994949399244733450417698010244708739194068998793949864486096507382242626598371627581936502748445200311405135179054978683419971037650527490961447105125588617671616287243608641512511585434897939528648894287275280001346647900464037090802148143417892451459142037334225627786124311504939538673154914301807513076219208346158363524777889398422685577816258107513675653811572525289459971693355011936383385504358052515369726186667414452893180633174218373906911269141228710898296704860505047616282159191243114803889092029063873568875812056478302353511988333337834697026480531459102366798061809418969887885004232005088691078868314884812508801707292169302496838154199840532309399751943999279693513248385193904181649344249740661790576810246307154408844203177924830035661450209574666217255501782021723382791217648505527381347474681455308978389589065237192213698908079548715681386648127695664070810438078755521959960629287750414382113491616682965587061656750298279461880931236824900727277436445256151455770455698236335288155739739585066454430427136356041161689929807197040346265312402529964543393164494192567204357838789745800427117531544407338317562943840568909939559650154376014752938628080587595916135726949190199028572326968212622961173516939305752674929640485968660297384507287165124720895639989259274239197916144136822764235955745259059480910376828863238212168930781438930384663576324837227541336978924541382637517818021820441855364758961116596574531253792838362974364938370054698158802023862327301520282305393209934827180827820886497844331236295265678956233860960168202571796066296263500729784239505099175823085327723026158902910179619639183396559784479535265181602501646833217327696151147174310515278859323090393803008452880513183582668295836377220608866245018020261878840335725440197441040627607216756108893239890394968733236976365370930796957144847089933010142677662539008750426382424114012378896011235200904583429029586962007460549476418144186207365195636061540275065975366666443041335224061048518715434816771201268861191645318218597437097021425903234144092915597465967390362307647324921114730981606857923915238135660773330776949778022198454664970726583467469942319156368142352888688098580522351959377642582974639328608954791463596671715281807184829395040211783617631659266776452181094115084759897164663320577328965584753581573660910335991471055016267988941707866650483834317860397958617302363269962359127248733057191366291045901157331847199410703318726388507295348416230057028103509077921020976015209473320703951015032744273851060996794548162658316690992780620968118261083751602229102068533542485429204776092943493437318286400657820303675061914522840674459904392183594175667839179228094986009596615478552937055435941223978368268382)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [421294165672377009887652968048072404377955817881316562169817376316,3451261557469807846606422484695688391737621666236193018320115358148157,30107896884559181424190,33650104151658129172031,275659882268902548737271360,217631442927400348351374913,34535655960183509001794,28272734678792665879399812994627079305114596689831072904287284013711664707,421296777706831685523982499959755143736254601140472913776098584132,421294165672377009887652968048072404447308265375148994035186574917,421297581494720654265769259929168606427707651592615278891085243974,51427927389630592653701204948828285428269123156994591346828871,51428221628778823632292345475588582296179986963771774490027593,51428221679669406770382383264629540934985498920456087585859146,421294165672377009887652897261363094106724825414095825232349537867,51428221661710474650860248205742661710567813174923988497770060,231611788668641592778092873753083658968317811633124167186811905745659427202639,3451241805188161510844367789314794087006984566857995402923008790013520,33647816052534278268497,51427510458053834214806833548847381404835992712840101585921618,3451289531047282307109139163811401199606564677242229978403505685046867,51427633150486746403040400146523591122564295085866288115787349,421297581175853815749960308925254023076544653313420953315017926230,231610684200435713480125666872073691132539027987915460064129981173881180694103,34977837320018503050840,2069076316737595693837745466247297751230041,421297581175853815749960308924589246819375366163605658206867465819,217631442927400352914777692,231611126127932493059075461946944603450659322863180149051816991303594964592224,299844891104318197011883618,651671232209655646527582597671771024712613906907805322237258409622,231608916935483533830366441975960798861748915974970081893916627294198933104280,573435903459913725475916742964215740284670621488766910420582530803932756132899325354637368201959975298714,696982702843813119293798148591810379392667,84413847921357967823208607157798512286,64475022336393367392896024818330773152,85080896363045947382709650666074056355,421300192450175735878318026631859824609186841964506491063165003428,297424236713100378507421349,309513494891214673652786859,51427510514925612892887461359932856468674949609540495208261321,1897366487865418634331703969373090954389191045582587850525717146197657703527917264,301050276248127121098680018,231608916935483533830366441977058530786972153140684258570446019005492773824215,421299790715664671130749141140672125350390582194743731500113372929,421299188530829650767834712722799028787854034379135937952055469826,15543189207885738997602695350313605954542901366906467939513648318204653347862878267177,421298987246642541635611370151649856597890893193724024133524563842,154871938216955635849167853213209372548,231611346889465656277029368202879611747880972192957594194498741421982377486213,81087938364829725631864089626882385798,309522350427393520863946631,118124522977559182704037480817668462244287762769126764457696618079545407007595046949685237474771740559,2535602258554342601146195552145,3451276370426597026270768660317862901311015098401425285952329665652629,4576211425201858456,11240936858418666293953748052032969633069508506,37783454024602115385247,143572851384055723412567124454508996514,421299188530829650767834712722799596784454619454455188267828422573,3451269784992594452636633259563377919771426218276940735823804397168558,105021344610109529284384611768929822639,421300393930564189743181402370221162993960478395716395594788284336,1897340247535481109138361892676063484429937794303638238584391350464490557460326325,309513494981304259997116344,421295371636105819554726877869690729261694836843380126596352354233,421295371636105819554726877869690729261694834777344790340882573242,421295371636105819554726877869690729261703300652283002307663013819,3451251684442978873792322583508506455085478617520353950489031830579132,34093528557769791252414,36749391376205698672575,3451282951440391968695556568070035284350614258329640793379522059610048,34093060229597429737409,37783489987423336540098,309522645737445874961622979,421300393930522274241375143064237272131649713830079834658509334468,301058836402119036642305989,379611415068972046080714694,10304612958345951031786379854620617,165507384894864844945265943631678056394,23131798838310122231743981690010189053075431934487858711395156834196168818476549187533,766338757117223152782361646199694621348031172199458773,696982702843813119293798148640189428180950,93547211562161028175344414271512174780365220521944,3451282953047526157417635535718979002188971790510169011988635600201696,28272667278931019806794266348116490310071529047693405141568345662817216482,1897362868478936757352478938106932108199199254081594029320486953359837796431210488,70000334499582755261945793891427656220555703759957635104512300216092516201356914407634425251040765951]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9405542505419328376937223376067754404674169728542015699827958929320154883695016011512447304039430134147067195861186926453923070427444363270804562293294588035207854369525764188376788236812939692819323084899341535992326837101015031078394085787156367427278605276294184905008137139968192815105509714144051807830190994027257259514459032777572516259127561333934725353365220768792624996899805617724168703336488870669777683142233307766034862737057074689558166500583687123015657909159668291752054070136542297580264558291288130489581496675553422466537694329847296327147563800577311082412911642924028778069211093378434767965783526239522372858448226035622807340201058774106198465233645311266669645679294536618661610915549537780706927103568403017974382974244937876993367345801425701273397140403143915186114701712463871675466885520310285348128406711322114316021587492396225846965182538444897929667057137164230807779889133807161849866730964780611056843698511434730133276346743588385765974223887914585654941833536240222928591345982441889698427167904567423723608308197575925651600445696654655379772683587238314575493125411101061544867475357430787899770169950354099546912033296764464205271964481634910628842244834622118874539036329124291830542160874154869579999817927052340097644356081333293280341815693569895112356474906220281608259104778702335777018027461410606894652201118468174551264856575535466884732061128916566553575124237773377683861756575541813320984830667792377277827874546925021258492999609955567453845792853651823399570651230784668829644831857385098683070038664436115779289285236136394214219135059992089049820829721712963843347855048948163360188674354981900586862427160099481591937448682542403507938521672419314655422798105606389248889102067853078529093268016724807825698467039354326225306997381803804262467910558558985519108030893137445424781901182466634841147272676276588399487750855597623021747543726216278048297034804575490101501215679309074659105772516877341734750427839764567946036734352550501363015196133543542306102317134527734046943297141889033530920734019214490216229654769215474572242247688580063427621095843086032696740635338036463130416550409990412562423417513121715016011222038484405698399225579017634024728596250132619956096338267549599077391165662321699292564706184738345573786831592360611289593513034116486504471007710152884321310474004750001824628519267230882916981863408111362073872972779695991814005573075026324046114454550934242029131848023749938242477441254652513062695372059535186754648746901372373842242361647416300258636196838696641166026886451669254618009077404079331842862713740260849207383156271086167735304671822552017043317126448604696346699755130410568655885073167486264730425975265751914461557945091487280644181699893943326414875437371576904337135783871654196323229263618985015533150255924442415156518808852864069569348146681737787977949154762612682728344745672182205292847404382639334782563537458382344337250092489568678561552791359892230267590454170616657808760663347173906963994472462404338795668588446589229960365977537354925527400862879412300790945631364966632943422630743333677125809260287374630354624544635574272790460954653026053016546137017372175607238017240632297398869177372913494095187673725)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20771574415885778351016849696073736,128285918066809520946887028202214565900,10304305949216208257478206214154256,588077058089870051169119714449497123006595,500936855043853420011245967674161800816772,93547211562161029392378130639611159832523335936133,34387865828215995050124,51428270743471957304855364143583710804379464035632885858740365,7870416797987819178001300456384667,170161386622325797869040726342818670792,51428270755453714485776865220470784343687655689298915338660109,691536855745082318962511251065841807665589,51427510458053834214801387701748650604504705815314133014194615,51427510458053834214801379060711873848830386517566099836283320,421300394028601988856792029999171887517457942524822233177939421625,309522645683327904588474810,3451289531047282307109139119193568607977159180426451881229572872514008,28272963866319141141825704644623629101713746739132514338576720122505767410,64474454428924465145944010310200109556,421299992196011209493806257573714186840995451189066002515931081212,28272909946427615406050506314960780957337637399021468999192607972928694783]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 20815225430826704623858754840132937824607803854542419919475173033765376315814893274969682158176211959669505538515184243759238700331642181499492819649255793232214671721402215625026973791379028116520690152575843632664217315658484071466589049144801715898180856905678843508412193543090476576065801532922567632943592546044760602200156753054005588523042663196260929489059083298794641375244650807807001573569096806145226508108881512436184949505691416507905234097221493302628263101606388657828962947127199701492805060132844197377304180821281455115287933629404212465312725106184586287349827997575977921753629657809149739697824311215355992165527342469632657437740054222050923234437821965992966689489625641992529044553150153024575553709896683356251461705417938042127253562586467205188609127543790596203702762392622152666779273027317265190182377978718718074668425234481987431330507310541530009962804080260568095964968683590487675990316394808908598657962656459648169614507317140824926515805201018827325585557659953716075324766746635133816681614842691393533914551659845815789052208016218956393560939500581969875628468444780750651174145811567585283639596793241693843612524632142517766863506832628035313675727710060247871233401889754013052938246400652628310273003304874406790842832951385662199552149354579951769768998991600234399587715253303027760980608867265603550906926452466782560671244368373029271435715475226103206249177061483509339674277840993172703812952704592444791293121541588721142982530588191075928911781648645635993909957387516346008208294002913226820401080876405781303774371822198505580262983716994142603219191079766579754480345050271293181795668430513681086159557849745064176818776115513352844346359678150050058794620238315207117020240550665396248485795618576256486930167053109663976187320859951773632255088945919977063078860384255361968163418440695364799328336958148532891789544443980794206767122171938357019468335893307889351377202576329018173927383992983247811514584683550539340406123636343943328083614211245940447541904187495938878045277566063019064423315577339972874027999864849786953905738080970544835363622466852969133089904194344728616676383088398133588332741392713443142646527379230627618035657673674160585823761441376330338726279748304789072578253620249045423095462095374307234327488199435564672713181558819504394674620735168893146889714005058568516489287727263427633990927035011122995401054840550671986381889740551633865149954550582955203163771320589130500706581862644539945010793824235408555786162043723310547780014636918586266431092342654668348432250987384496810881366969356407780814356684576739470320564492643861561438502978563094096896995863636814189244625485118972683374866994586744392750657788778329424657317596719180674859597814652258350671511664399337343342813815027639964650068642469483801296512489818360426188870975046907524080195762791644591079238436493679451181272675993202063737119728280216161414693292624)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [170161387176930189171688992230809020964,51428221628774438904362009751700887202876198000011009799924261,299846663649124513536059942,33059303885329165888042,1524632498217169290331974388503337180473899,18499657307960841639601579058702893,20771574415885483113035278138190384,11419337390776704127111054375274216567612385843,309521760077517965122775605,309521760077478384851757623,20771574415885483113035278138190392,51427657670423073676114120833702481599327982526701554608548411,421295170768787426533706958000321258565221914520353777157067942461,51428123617913723785255240087560614865669388688816884759308864,6277841126611947464589267510452419587458186549198593108546,421299991999890702610540553804498533446951786043136773230924048967,23041778044314926414897535674624584,3050435381382128947448821459534,51427755750139150773044348259075408036234196590211922339473999,588077058089850242918679794960739932809809,421294165672377009887652968048072404377971533916971552349088557652,3451282953047575197263981758853231981918612434752001332066083159321177,309522350283216752083872346,421299188530856600493811362105158193294368627404961673543066495581,309522645683363088961088107,3451292822056396949521223429066593526703684860788052609575345548175980,5174301065441922004403806398920305781714233965,4639055955431405623320405216422988190795311726,309522645683385090199988932,51427510458053834214801379060468484940838350358464109803743945,766339125392388233060814461576395689101772027098573517,3451289533056715084994373285816037479774904721952476428016281185069775,745384844730339966626131676129392414696367711120173777,421299991999851780262972483703845199339439893964420537452925299430,51428221628783573512613670910072744271886314883585656270793448,51428221628774438904362009750727212694821443144672442246245097,421299188261110444345563173012023618094346055869404708769226468075,696981374102783342633197795423546388785900,253228319048638126180440218127293557489,36749301304219056876274,28558900489821458297999870747519735,421299188261110444344671115980163567960340078108778419033213938424,51428123599954792156349499396347444755037504941548738802789116,307100218566832089459206910,421297581494720654266884324413013962793128991406052752423136439040,25680461931753281727234,10527149665894360944619353851074914579057617669,170156843342767539266515852741549239053,2080058390325826637983610346104367606573838,2416692307115448039883957447439,28558900526093807769041019041917737,5709682307680071384387426043014821700629572398,51428123596963464259961849010310254503604127759925358025944021,18760793830802231822175192399657271514957250465099041320165738410100569377183919549413,500954137036049498683407419134532070321132,3451287890565558918615323291752771562299888004224301894693416065739770,231611678267640236304178456727048076328100241079180766340002882417455836965884,284083392185216093390519490391600866930273196776614639303279776959997567183871]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3121653177562045048123986309903290676889899759101572343684891324178140796830081638740230685814546859750761778727142847539714923984684532731378038492388528611484586089971379265565349107425015699288720134974849545245699037726359067140879661067360442761090418713356320465451747414141833560877587194109348181102986269268811860947288422995721731773752276700712280952917298699225105473751856553684884750706782661518498946735542690273985252659503173395942088814150790495148741672199065441176183835859272857437879030390916457490471638440322861711866153317600672613221227708266753565788939480022103878457590578660945019328255235188313411626701094286353558965136660486574556181673807951502406951627467321906287696270545948471470845178286633518975364759474504416799532431781292340325694428359011309908189380943793289492375031153150277429011603356028739514340636691164832262804663202837006169068309535710019510655156315223647508422744467357744992167895874462910099427517756970638019069029627894370927432109593836414406012986997278788057792183273485706541596388259598069510006910491060705201024572112205970692823859000443449669438271831648536460192252851809145955674042756817639093119320742869923825759067637142079360284292329860711288292221827820162659886488797172876999406884887548071817112766924232327509123431367808249107658467317665156811173628597882746225443446204235655669615968398268790676438951510694905759038646354997918479622110261116069087104669600299130903472191417519776893351776842927194587544712406586835314597370981425465294278432802810327073556444023460761182395583677190133239247116531267795734244053883394527440222282099299318152965372139827416598185320103025453777862204758199698377027411950495418438613225722434565894011443074083396059485055451768465420446669419171392053689857659533123945802480422331845271206349949899333837962679069990946715942453485111761311916517080498631679748420914638783164713580641988001580799973210884957558065438458158714223912886778687909400189765482716483975776783069994309092007661598140437236945865543733578809068515839401802277869304236983348775211273738832084589044714779624506317944195045963256051651470340517623489582314574570668782362331626358372965335071077945066784618650853126557660420057294640136201350657457286268268057137113326748945731709239062650786385033984439985913559470459193775361365217748246462074483676024465172330745668158708714238552854253931534562243733426689343287157609062875507261949532896259856287441889890537344473427815855620037778240025545162729915615471506166259818480140383509788651728909361505537849214713942407726106771762417627209713965338994795242636479721122781543958437458789657067363440515321563590907741916779238395714812872722513751687256630065296392526858448730034404249867742852738007761713030819231729057844300450725588842521931332430351223375963025902900465343582773191940111565098353128771556843368052126398910368419617143025759212563159620990096663673891202483211146421674683563192596861783893784675266746760445846805249415420633755243551910880781419745)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [57422820817680377751560356168908478951718660431424260778428058480117942556936867922769543290057573392932099206169,85080734143383199721572292067683249178,421294165672377009887652935380964693190047346785705097923585289434,766335470522969049207560289122843226668602859207961819,81091670744159159619976816494625860831,6277772272711649684423997359857498593680248421920466185441,631625222361430574600788342190643834662114,51427510517918768246141150537468807186397181719927665099451626,231611678348534892073653794099692116368594434264532903400376885298784533130484,10385831768342660890769587916549432,24990186706874328769009290004016445,421300193136826527829153365520176873567366095803817842830432185662,766338758366386134382501032587099192770191981365964103,2535602258554342612147755265353,160186253972428196825429833474640063820,421297581175853815019120270934818814374774910137101131865805204814,309522645737428285728435540,421299992073462461193293226310419809104900881464606788880069209432,51428123599954792245552480190469937321180378032142184826711385,421299188604440331697263398297513588389593642602483607747639029082,33059411727627567541596,421299991999851790128331554030456004101619651702622442584529612232,51428221703620862361043979241604922014516556826586294206246363,421299188530829650767834712722800083562285102224460665019903684066,231612230569114247797422102233951324327948132163333657926482960587111252536803,2582560206316502191478092824489767236214328278777372446795735794564554015408763238763869620437684844537064580874230345215]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 113023806224265803988484119967140772016856958491553659007202330673596212558287963117554581011388164375460693876502668805128133880362704975286502184226296246380919071738314838530452893205425463610517955501764727916421082466034586731258784024668964021689145853909316205902712960153683368559990108635781833543804433374799441466973110579495553413474620908519138253109126976331196293810818348268250736235233513294675488557529389358931441750986008332946964198865293675535436927508877743886280390890226837373839891673650984199086463186451469370046430854543490340496768198059514961770747119235951058083802241289334149786680605006373179749447644953934203223106228446073479621405653368349996914246643270728999809326329474370608946850110454693464282852990647290213517333147959129618581573886585136522921659887473086318385430878266995297118786770274297655723020412264628267819428001703391340369473367160356279382933622729946004815701487671439338828184693995085569735001889048365364381572677801061975974020969009285583666838334703364056237822321802205118434390172922269803923101114290575677175796050823904353506166272832108802728194963201425314449549040207808696466898229819020272757055981647975276265142885867896210612651477085142494657345547755512451261094735970887936393116244643080130536400098688709711930241778470991700769389569370879622746229419626727038797903647461216581342744705030377736645224409600028901011142646139018221940369120498178722168200525572117784490287201209510684804664570454414245828529737755405324989343383547113222734569041740483060160764565185069641782046077406097717115777793215295114477689955885940668255600565935355959120541751102914439088924404781927306931554630569180745922079331013220846944864931561070134310292906879146272019464400484507334330107166454986215030535464201442873327500478956292667875042206274952222389096930459662022608759770331260826652814561076550028973439458390108535135282776594182551422706222550600754484226421443417269723922407896173894634800282880163819222578708747083993939181543951236146904094064519075102516079235486091190650129519979157536130447733009094509329820145470205465701025750729202786280412557218909967233629045799214463560930409407092631462702334751026733011951342837573961010097578519732272054311280486625926721692021497387163789289382635322608812705888897350018891140662643750154072564785496000089804378738164591569705035852991145632953839367346958918285082453618369326483009879043088388408832561899469151336739365809228241019525271827081737927597468759472682927798226143842943345819256716825605077902682247574113783385670697376558382404592365545481722165707022804700559501078167480299443660307074143129070015068605536327172207704366664562429739585236846781774787422405640350774667091055843737857469804143746397972827495793453339007398648467690240331273021520930929257815397871235247741009016335181792430061863441245745552105229177525443082584288150422741)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [127328591696949681980499699209239808227361893487416591318619412385315283452574127171972716,51428246223544766335047830721273815831796373876654236859412085,625343160028281840785223337202510003490054745445609282706112163452,1043087758939085629663665265096050443400109374236699115996666601589516174178017966892409040514,51428123599959542616490199992627808410672507950220019739045639,167500902290728961166086688406147903242,421297581175853815019120270942795156222058030711761674069724802864,421299188530829659171692145718506915187873286246605749623544786779,3451291181574698080961907685480537038332875945437585036186580098658246,421299188334670221537000938852931664087045526721262055181379350476,15543233682001649871892458610104983808076770595403239713853382627662448364168401563598,95279745233216078690959673110881423365014051605826225984260558437547730586740825513616885397934790947839324938258826728326775879762592051182,6394115464810546107484910732282602054967918110797634954664668839217273459935368570640537673623669934164577094497937690767546164198081626598640889855]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 607301443600082158617421126674368956914662714386323528158715378126953155012322101003535085803072196555699645722239546447073707313913088663534954304902282544474284327433820315275593277248898626384054236608014294235673103288249561913847145462325277332585657375851499840078285207917906188673947549191167322231505958134434465189060769289319605643079891064946527184236454118202639725636540815163181878995454648019229276501991175323123376061597828330619218598102812557138937154832371053134827414867318062851357117391760466038162026441722935010802112769145907474653290645882106614375341878091490251127026692357164512379704244466772257150998504416050666864479876312769999329820820374154741438566160874228420767119417701792583946018072620630759401531473488474629915190244428778024833846630202860933982214512494659586401985705236027823123791904116192209234326546818055879447360324369797415972185884679417493858425935319896121403305032895616346223917607992113081993796212632270762032950938651547429663722935458793273378289641512693811707284906926368167624123978256911402285071712261936871665346943526424690708547771256912755172971619293732028676220269403353624517271025559053160336813952186177147998502424697387202297175483117696208258631559109333682973571531666775346370371235514272321498804396236774583860877243334306096848543546851443654070353281987553086076429672159814096504840318579652101832401126032692780618587890099933195444427233805507002518267701854527449618248562495483505872556440613967000040889913744138603855782103218732791616530928601197552234993598598599577526577320344009432772865395044012314283701764228256405402015823419999878673251392943639767086425427314717621786531759352864566326954018225804519781461726285492070653680641650863807613190521579916349442212745564289923233032146233821534453097860504122406171955980181547386439862075127978477339654860923449697573901279664651928952419610366112056747544234864072751615851356101940595431596437546539689427254389361814570726195045981008032680084179241822736431787500482766707226943614704024875985390460666903686560372558815310884490282818073788726280961422992014235017073533458738509261407941177212980659258409639379141313978752656035367464859838786451767551781549981806562141644210077788063231683604981180375355867902938805082244787717876538773470885490166026408625689363155696069012882432373960137364889780158129968403254532864386980595085934217412360733981735686213235293954359468993772220900124438410281482503288969054481245965053031064574605135953522683168440450904252834389915267111056570756596196844430261049452454785170520888188504251860117681594821643535350757700147686114294036601277465732655438699837384137421722908224848202655869128547454811815247536261124868488328378372996651216251590602488548723995329659805218600943774501467438923623448730824042620508325481791264593532956112457384453206916442584219912804)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51427510458053834214801379060225056372826465082872611585405387,4449958886924628435,6277772272711649684423996467332440828092887643851682918871,766338758901653043739126247413716838305397085056184792,421296978868443107956621471027179869576181642608371821532026941913,421296577035828377504803119764699052560872669859897950591553286618,6277772272711649684423997197598221762695853334544681710043,6277772272711649684423997197667560917318476563439137239516,51428270713540403772318472378772186009228102094826192220631517,51428270713544424284494558589521019923131881959155221702554078,6277859085543754749067628143399317951188309948779845300703,51428221667696785892612735242265118526784846772050821089505760,51427510505950531917895876650665965100799965672418074426257889,6277772272711649684423997197598221766385346414008249266658,421294165672377009887697580432157748508077688162306415892731179491,51427510458054565054839369495433550183155464461079928795738596,421300394028637918047891781926802410507842191710244630400940814821,421300393317518071584313092342545498978451234487335675085372436966,421300393611763201741270260525701090484385403637382097244320084455,421294165672382996929244114906591075103808983479340612442672509416,51428221706609633209385675709331457497421355601782676256633321,421299991705612645917597540924787695343084786391143284038672757226,51427510458053834214801379060549644294654473252451794356711915,51427510458054565054839368829602449243644666106210339953488364,51427510458054565054839368830657293013868314645784820645278189,421300393856995424315558986991856275254429313232522263203951849966,51428221667696786472432110404061320206713521860908220244996591,231608916935483533830366465925589914102470917007581926798418921917954030219760,421300394028622952271125524371285217709114330007324023489123234289,51428221688648873722200482654123114553176972504212054121296370,51428221628784304263432336361531974874579181346577573850558963,6277859094679522655811999106015467924097788075499546653172,51428270668635765965326480216963900188497773958070607914381813,51427510458053834214801379060225056378872276051637150776472054,3451289536271081575078221122186444771563745057487591692085016533053943,421300393636298107498751458362830203462265697538119800616079241720,3451287885542724991890138555371234600087738466859030606459494921155065,51428197108845785050140276017174808005272479682276230622523900,28272990839434264590789615380108029629145082822615497346879166318879093247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3715021201006725421367013591231952703832262181921834053290509788812139554172380950935598627589068261673911672411712529740634698101392436845654030141518059272687868533680414078187493395388071399346710363567013955374302917744271486332226504635928468405856675656093667080385953849858630310995730243490973379527904006170968816214320543310256255830971146795137193920939518400307053731738352756415213412054771621112746626981429904597463907376797713505446761037981487017238226859334292463201226848523997761001165365197841663229902016485833330192550156834216487415660746012311916548450947889198837283141255587358473060185053590639691399819677142987924301744736928992905531591455459896969501621755440513571099235985243175033120545141387673627333287923900615391618988499342460345895927169273062219019179963038739083420697303421389012708706409005799808565305838014432012518841584017904680071017654880716136468561908096045322751156700477529731486430191850959700899893291400560015280624826474873760402720322570654077103499827483324641823326883900473826833151179830769033864038665076452983263294067286698531817866820191055167748060411976963248266657024220923484675113504675425628942713524710199351476407298591339496691410985695175918528440003822764772874548336326967233974380932525703989142935315848075599084349524951700002012273374605739792358598959811492963975384213335249763078677816262832029581306359461685450137853945903110216442928163002850521834295339970645088450440319480202669337003752953163476619660351286891798803648584469505887482909862401709040985887319450226767448277961654167846324274232856623869418321482624723303498351150071244682603280216271116225201970139001857451050764082130189766180413671034034405291447846178960884981330537150197745462989798924069188280551736267425864176878954548241969694715162094088432996138434898085277169633493426067298331858678314741674861052188191762129950397895868410278261339091999251238524697761477681069377736454937940446274373829274153057177289668629216139835137924092133797743981066953811574636227574565344291291361993997937729313140353393095774769961062446843590459643405324212502039139042463655944994851597088152164407855380205057134296427980129583085801023099749095222674683032313931244578066571325641764363686684254835203177908096319079772603981516007031715000917217003536951942992831379825096267573384309617244907687638123140523785863735317190621364200833859929411862439213281075186415421030961225099265021720495776671745436704136105572556497510819327676735120470942726365312987277898234670664117087359719032214936247377678693544840098378477031307139386316015352066556449681811525782034683993108908917732996950822049898041829861409829445443070278754145180399644694914927448233612411032850317874187226274026567673704415350878373134784319048932112915064893650077266010054805532725659052614659885572026593528353744344621759146514542542973413729733101432949431016271223405903077108629565744721894337019549123571920431391274319667356305714952328949143220066798054368)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [766329623133746299368163631263743928827384714564121264,6277841126611635226932569256520093534388152396940472922908,6277772272711783499786218451578609670168510528114467451680,51427878349773284945257737481561157341546919581931363176985377,51427510458053834214801379060224739450497770669224869655130919,6277772272711649684423996467312590264953269048964325159720,51427510458053834214801379060224808784818608403198173864964905,516739858509316751070875124702068283373363880417275204477150737195,6277772272711649684423996467312590264953953596108759282476,1897340247535481109138361892667070864453972871282261300929133661470448424856466232,421299389324525397180056490266860482126565089931633213330856784701,1165311908147774225716284505872802366504872103920998334572919517730467687510619246281083106120,51427510458053834214801383713496636932567325425423152663409598,766329623133746299368163631263744519267345445717717951,51427510458054565054839368829602419529456945798239854850388929,6277772272711649684423996467312590264953142956974073099257,51427510458053834214806833548928511043251484982516150306780154,127329805864990134620756187120734157854460983483676829194190800489808026502007043757257727]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 269898246134442468104071853256467801853831913870698539464579918427212665928229351045256854743182487920787673421360263185576277507970655371889477335739628468677575680091783757741601609647136566852560193251812572256036396696676653910713997887450438217132374868477706762984449304549488392488819572209440312836641854731421636716417698544709641649057164436928292714380346395428131587473243669825057646121336884927448311912823289790233025872362527289090765036062161435878418735354310928572781389589701476829852149300225148945803905370867651179661998367709413129517176995791206535366523827580302111176324036100232636839770154795155585081298042698038902135947097709473610245138776953523104881004861225007601776736765410980528185028560455794098983602260900902605298076378770178206814848554700336827180961448728027571951704767765268686258997119172426938158067366112052797204643137699752865491233965787038278774746913511201097455602178834650895627764185724060591198241724068413228294657935885026498694372047445177955934522210891998233508148080709960299169842189247882172157851737629370375891694547991788013266315894093495264664500823628699939217783278019136250595564125814456332275375118371554949640666027937691263733831399895598466541355241468066835791873932882493540297928191930090245916400524143002808839282893625566161589264483378351106895479105166301264561477472107192283389949274778972430086079688984497222678205455265923873996714952003038508580986643136057457329660324613272544376469537910946538301661245479890335726644571993929913653809322070713986740588122308859157670123970184563126730938236838128057409169498075320711213786195131605159974559070853077671559620585876234505864170284522905272309149180596795180350072287396189253325046933335252318420116688631871673300331113768139333637697398752579297815865087669199025271516220885419389952834519098506412015410688829944791146489963737441186341632806607862202083204900207216103189945212524377977011559273952479071071218226170270051015204531882295165566799547349713761203445465791062728762880391733919350209372201699950889382199904594249306313816534158132635443152494686264616815615747728828077852406117927651830995104785133608043371669169683319373589966482424886767056959184891211424955178234226012120329700639802117268622839125302939655660979543562946814517806043432168578794610209501482338038340268855954848346313045700744165364975386922467433839047576891378618392584098465955607972220568259129067817426050653039345862662188481393832858703063306927004985524067822602006723173438805458357099100320079086450809921375121144210077225176753653217028523829055274426194642985710204034148771495076183125812255954984952753945805340034410348524472065296738353324038262011400315037202412518032143057721210347027025958709680961222415827718413702908088921972769657075751847416233756881139506176306025606908833886939584202035204563182604729088760594527407579205518701659899529445547314662629046221185404798311823533518543099258462875468988531502422263443193189755769313498624073548224688664709660466456850584568526707494780250931756614408055699577563461661526820913081762424)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93546096573943640059590287019499991311921846334541]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 78 s18 13312 (Replay.Compact.unpack 78 13312 706119287143850100490998423667243994939335647584146465859789067886657969205991871928116418453357358075109681230680983551416689108732924653706330605164737553396325553928188291123410841345755919880223229268082455456630531784310980514166002849269400807360285725051323064037510451697314763402559909857956467881028504780208768732306260152832673127623305610293119524479022637078205237112706724730115235053351002077635873242912705700)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142103778487185768059022548394923422033634543566870424426905600 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))) 13389
  rw [show get s19 13389 = 115792089264276142103778487185768059022548394923422033634543566870424426905600 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089264276142103778487185768059022548394923422033634543566870424426905600 : Nat).testBit i → i=29 ∨ i=41 ∨ i=112 ∨ i=120 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142103778487185768059022548394923422033634543566870424426905600 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142103778487185768059022548394923422033634543566870424426905600 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142103778487185768059022548394923422033634543566870424426905600 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=112 ∨ i.val=120 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
