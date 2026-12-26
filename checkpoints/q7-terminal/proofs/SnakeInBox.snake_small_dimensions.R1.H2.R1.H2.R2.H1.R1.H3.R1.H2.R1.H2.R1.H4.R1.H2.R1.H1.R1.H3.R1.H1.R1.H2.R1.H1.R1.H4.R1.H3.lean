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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (leaf 58638879653990817760051331) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40134926082057) (leaf 84122371432581))) (.fork (leaf 110511187435657) (.fork (leaf 6198790635083801870468) (leaf 7379454313395251101828))))) (.fork (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 1138699) (leaf 41232558546947))) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740957921293))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 6346382602072256233604))) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (leaf 7600842271574514024582) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416425328771))) (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 46731190509587) (leaf 15944596496389))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 99516071190675)))) (.fork (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 7822122132367603810436) (.fork (leaf 7822230220957683957892) (leaf 1237015))) (.fork (leaf 47830836387863) (.fork (leaf 100615985504407) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507029) (.fork (leaf 119307817394327) (leaf 88520954912905)))) (.fork (.fork (leaf 119307817394325) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (leaf 50029859676187) (.fork (leaf 32437673615379) (leaf 8043618171440365453450)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 86440483642843358226989070))) (.fork (leaf 86441664234464075638292494) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 18144022470681))))) (.fork (.fork (.fork (leaf 18144022470673) (.fork (leaf 18144022437905) (leaf 18143888220177))) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (leaf 91820295217283))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 55528894308389)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (leaf 56628003282983) (.fork (leaf 100617059360931) (leaf 127005875298467)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 31338833174565))) (.fork (.fork (leaf 57728185999399) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 32438747504683))) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58827831894059)))) (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304007577765))) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709976289488437388) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 97318524477583))) (.fork (.fork (leaf 131403519221927) (leaf 131404458746027)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 26941189333009)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 132503030849681) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 132504104607889) (leaf 1466419))) (.fork (leaf 63225878454323) (.fork (leaf 63225878437923) (leaf 63225878437907)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036)))) (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (leaf 9002857885867424645268) (.fork (leaf 101717107859607) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 106115288719541) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719513)) (.fork (leaf 136902151184567) (leaf 136901614297241))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 33539064504365))) (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 33539064438813))))) (.fork (.fork (.fork (leaf 68723570860077) (.fork (leaf 68723570860061) (leaf 33538661785629))) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373)))) (.fork (.fork (leaf 1564735) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 106115691372719) (leaf 106115691372703))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 105015642808479) (leaf 140200551833775)))) (.fork (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 7121298999747529801888))) (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))) (.fork (.fork (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 117111747322053))) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377182341)))) (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703)))) (.fork (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 57729796874311))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 15772262603))) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987)))) (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (leaf 1679437) (.fork (leaf 44535388921869) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131405532717255) (.fork (leaf 1712209) (leaf 101553901350691461298487368))) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 51133264076869) (leaf 51132995510293))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9003002018649834291348) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48934106603545) (.fork (leaf 48933972287513) (leaf 123709622509781))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 122610245001371))) (.fork (.fork (leaf 1810525) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725718556701))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 9298154428528259072156) (leaf 1826911))) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 123710025195735))))) (.fork (.fork (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 140202699612319) (leaf 9371950412022486253726)))) (.fork (.fork (leaf 1843297) (.fork (leaf 123710025212113) (leaf 123710025179345))) (.fork (leaf 123709890961569) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (leaf 133606166798563) (.fork (leaf 133606032564387) (leaf 1876069)))) (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 130307766132901))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (leaf 131407277777095) (.fork (leaf 128108608413863) (leaf 131407143297191)))) (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 57731273498665))) (.fork (.fork (leaf 57731139051561) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (leaf 136905372803273) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)))) (.fork (.fork (leaf 9150666052579047833768) (.fork (leaf 131407546245323) (leaf 131407411765419))) (.fork (leaf 1941613) (.fork (leaf 68726792478821) (leaf 68726792478765))))) (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104396091627)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (leaf 1957999) (.fork (leaf 140203907735787) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773452463))) (.fork (leaf 132507192107241) (.fork (leaf 132507192074417) (leaf 132507057856689)))) (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679219) (leaf 8255332451))) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419)))) (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (leaf 16577880243) (.fork (leaf 16846315699) (leaf 16309313715)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (leaf 68727329415221) (.fork (leaf 64329148571701) (leaf 64329148440629))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))) (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (leaf 134706483601589) (.fork (leaf 69826975260759) (leaf 140204444672243))))) (.fork (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 136905775456473))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 69827377979507))) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852565098911132447113276) (leaf 9445872513900345131228))) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))) (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 140204578693311) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 3195139))) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3416479)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3383707))) (.fork (leaf 3408145) (.fork (leaf 3457297) (leaf 3490065))))) (.fork (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3375389))) (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3473693)))) (.fork (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3408169))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3375405))) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3506477) (.fork (leaf 3359023) (leaf 3408175))) (.fork (leaf 3457327) (.fork (leaf 3375413) (leaf 3391797))))) (.fork (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3547567))) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3195211))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3211601) (leaf 3244369))) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285)))) (.fork (.fork (leaf 3359067) (.fork (leaf 3539291) (leaf 3514795))) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3449251) (leaf 3219847))) (.fork (leaf 3375485) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 67)) (.fork (leaf 195) (leaf 1105931))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1138823) (.fork (leaf 9664782352) (leaf 10200743943))) (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462)))) (.fork (.fork (leaf 11543085063) (.fork (leaf 11543830572) (leaf 11678048302))) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12482723847))))) (.fork (.fork (.fork (leaf 12483354682) (.fork (leaf 1105999) (leaf 1695879))) (.fork (leaf 14228185172) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 1695883))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15301640203)))) (.fork (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (leaf 86871082516496) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 102264245534736) (leaf 9664323600))) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 125353990062096))))) (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (leaf 86871619387416) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 102264782405656) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 125354526933016) (leaf 131951596797976))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 98966650126366)))) (.fork (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (leaf 125354929586206) (.fork (leaf 131951999451166) (leaf 136350046027806))))) (.fork (.fork (.fork (leaf 138549069316126) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 102266124582956) (.fork (leaf 11543371820) (leaf 13892943916)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 98967723868206))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102266258800686) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (leaf 116559910174766) (.fork (leaf 125356003328046) (leaf 131953073193006)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (leaf 102266661453876) (.fork (leaf 12080242740) (leaf 13893009460))))) (.fork (.fork (.fork (leaf 116560312827956) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 125356808634426))) (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 14227767375))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228774996) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (leaf 16644694136) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 125358553464916))))) (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (leaf 139652204838996) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 43] (by decide)),⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 31, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨(m.upC 47 1 [45, 43, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 44 5 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨(m.pairC 25 0 28 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩,⟨(m.pairC 41 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,310099059052557,327691245096974,362875617185807,433244361363472,362878838411281,433247582588946,332092513292309,340888606314518,340889143185431,393665701318680,393666775060505,367281180872730,376077273894939,376077810765852,19596021789,23354118174,27649085471,55572729889,57720213538,62015180835,53959954468,57720410149,62015377446,62015639591,57718050856,62013018153,230919187501099,230921334984748,230917037920301,459649822396462,477242008440879,512426380529712,442056560644145,512428528144434,512430675628083,477242006474804,512426378563637,398961164933269543421546551,55572860984,63089053753,55033827386,58794151995,63086891069,34536232497912903700543,178141553659968,459650896138305,486040249208898,521224621297731,459650894303300,521223547293765,521227842523206,486039173369927,521223545458760,21745864778,25503961164,21206896718,56109797456,59867893842,64162861140,490440443531349,477245765029974,490439904563287,490441517404248,490440978436185,525629111111770,512434432610395,525628572143708,525630184984669,525629646016606,33021399135,31408623712,33020285026,26576785508,22281818213,66311589990,67385331815,65774129256,65773604969,65772556394,67385397355,66311000172,66310475885,66309427310,67383169135,60940718192,274909317206129,274909316681842,274909315633267,257312834621556,257308539654261,556419732115574,547622564827255,547622564302968,547622563254393,556418657849466,556418657325179,556418656276604,538822176313469,538822175264894,538817880297599,279307900129408,560817778692225,547623101763714,547623101239427,547623100190852,560817241297029,560817240772742,560817239724167,543220758712456,543216463745161,279309511921802,274910927491211,274910926442636,279308974002317,279308972953742,560818852565135,556420268658832,556420268134545,560818315169938,560818314645651,379611858025047785011482773,33946116849130403926168,295012731564574974149791898,27451673835331179581600,309522645737434884140306593,295005647204103767823323300,1851340786573205404646491160354512563736742,23909610725211147210921,2416152747,6174249132,10469216429,36780085423,38390698161,40538181811,44833149109,3490025655,4026896569,7248122043,11543089341,37853958335,38390829249,41612054723,45907022021,129756600832198,129756063436999,129756062912712,402469848453321,398071264547018,398071264022731,402469311058124,402469310533837,33650536567599693697231,33945864629959086248145,191337842970834,200133935993043,472847183614164,481643276636373,508035851194582,503637265715415,110874169560,26714110299565811962074,37635807919851809476828,257527913381994995692802270,276870726549865660946780384,111947714785,110337102050,111947911395,110876397796,114094936293,25475964284228668315065503156441320,113021456617,82956423402,1911606725867492890238977347820,3050424500902124420003460845807,301056917940763964056211697,291385511383846930658562291,36750364204313750999285,20771653705709708026163038458679542,278084965896596592349352184,31288614639056880046330,297423793991242605182685436,309521760167592166357209341,28042366043830084112639,3819501137640591619,37783490022612003590406,2535609512110016986025940717833,113022505226,27747218134252147839244,37783417958417406103823,309521760131528172886528272,2535592580064073812629827588370,2535592580064073830226040197397,309521760167585565797781782,20771653705709708188292620749050138,67797605706495997883648211980384342303,309522645683378482124132640,309522645683378482929439009,301055294375075096216506660,84567036198,3119739471842978618173023195431,664302963572076130396118206641637491347752,309522645683343298557350186,2139382857244862184151906390315,680645826161727554313344698854611398824238,20771653687573164220604610439745840,309521760131563359674536241,233350725533615477018628403,309521760077484981921517877,170161387157184808187556202357419348283,301056475002715806500065597,2535609513290716715134036709697,20771653702081897369456455469699400,3050424501049752422387882791241,37783526058004213338443,2535534550886862543083012657484,19797493857452180357032899745354063,2535534550296548722723844034897,3525801946881099906468214346066,82956292437,114095001942,297430878405763610013012313,2436495720376259463441191571802,308303240906033336071000411,114094805340,2535609513438380711117683921245,309521760131528172617109855,3050406367162458202950262493537,309522645593277903078920548,23204007592449161808782309384982886,25475914766626949163754738743677288,309521759789234812412006764,3109780340941191454815375233389,24989077542822864908519858592584046,70456386216624323759461067773664432498,309521760131547963826409843,111946928500,372358007887384040822149494,2535605886513257809660708524413,2436528362258832773967503987072,24989077512599129068293976579412353,479958604479581744309408131,70457359891139638563532955323616924038,110873776519,115168022920,309522350517465511801360780,3060338910847023991884305273229,2535602258554594675168554422727,25475914766627096899847914417197512,25475964356764217491943257934303689,93546854973517590198214557496430164274619200999915,73112570400034631188710815710216786415,2535602251470738844647758500336,22716853402797709424417319644860914,22717170333583424789525594194350579,19797899912666431536179420566295029,2535607095586705494845100036598,295005647204108173386584567,115168154104,4248721444857843329249409896953,3119720129029576518541408604666,2535602259293131190784249074171,195868859424670205243167228,195868269128859846537515517,27585315141253940271372237661835775]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5790056575831039289710129980354744778858727853694909056954212613395812394397047512255658009232396719076976073990920623640885970679902333703917762526659574489688674891731290260918013132556542213854696914210417583604825751137682655511795034194023560575544400936243714340806482611775899761941309726543590134030316753318226407114805427811802304833831271299327736328406602850090878833094036641754142892460184202551624563522241208701764790576470099663225753637654192434200931432670431352845352061380125323364804754478307458324819023301621124068413312976325220400560609455579148406661083951053935403196862814320875422864971732966985779536816920110713778100806591055115829960612415398140395064046091362781244066803765743195386496438908367488014150676140218349227368281549920186584601758086753320950413288637350004679514443743103043518197532233369340950177293758292571718532123335131994669998207688963091575286678599150910169646528881189912167588521474822354977498111282318146940534708523293699381703509702198169207930834727029341810097974344328814262704560269728891110314239825728719213049898731247582327888778242851270174754173727946165247480848590315179147867359349174501645641525442717678108334406702305830337705613022008328189346761068540249176639710512490053645238571146896520515312067056700029582179509021697936081762023235621518754893216287619525555716730176262308330502537745226707885500527972496261515030978880962362417149778604345424974390651109612997472707194325777118972048859512487446696868553132041555167136565020858704068940381117178581684546495909734014691365365251975815552361937601595411930284491589381841077353858411235478048344746255731551389403772289521147288110262527474854332945018478910461169046289677239399568869847937874790108658654345799727777640065809586452084990435162620382926837773514637919507777633583761887994631526211405590335678110687414848260279024877691350015110736964395472739226606743977721232965642177872275395026813828827318199844973579896764458261764071795820709115988936588312211307281663449627164846341772938565995592930348393051350296149160679316310394200632004274811889963340046485227940675084592574670998133146477394338718566838825629590149473300757261980616079292475602007090502163595988694124445896375769793371285886092029039358318578113798904990553387220725341359369829381698077629026729410242259907834441035671853183710304367764170094102685898364387146925618018799661713254258356842183497482228503437228138672762833105692035290068965828643689675387116976408083468450108693635364367026033918479802568088953659380664875863336809786445475710586867250960579622771473960090853613695220162518330426420035633716554436386388864788924998437629175902002659757127618265187909523333026361468614846738474362316511477468834644966508683016469179507183659848410191370681026409406408329677803985954223569478910850418851345833899176581698860553674136314455264144284912477620355179290541584195695101949655906370385333554969811534590895770855728870874062115669992141353812887741977686700588561753458381150985401932774933593640157201797555866833860722176901470280363619691786530571279225813762143365279644537823128134646252952261998674550653081421359515447151319165111887857732081889780779518130784645243429172648197929702530169483646599081341442656769645213142076582891588386555885011088387987250465746574554315414258666328865251638078283892302828569517846344783832842957162365878625219107055266526285811796808601163746610743700825460371508591430854266050703524487448918231075470209967512026770077794220933401581624310173266328038437128165310217864650956062972359281997413851597296574905422546980026843426874161364318765995915414585757112664359688311850095568333450354336940423728859355735818844887721169819493249662576673381209634292887554898674478006328006409440032323894987319610465073738758844796859955134473351617078583827254172278959329512490116819905239238287783300706305913386857401043914072353536072782779227460749288262803131662435928671281825710082)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3119681441632695635102310732306,25475914766626949163759140548284947,295006385145928715806052885,82955506212,297422908529501641282130496,84566512196,102283252313,2436495720376259463445486867035,115169989226,84567298733,3119749143249625618192473395886,379621450313938518376616623,2535602251470702804849449210546,3119739471842978618173022409397,3367345621852282965716307153606,3109780340941191465814249509575,36749337333016075899594,305885979580639835958940364,114094019277,309522350517430315079471822,113020539599,110873252560,2416716485041508486718147039953,1328613907380509462449221802106374469063378,2466199027616526871086307971797,23041728506159402222755220095013591,2535607095586795566837647446744,231611346997318608388455620690088190569823002300785669715279339823078965154523,34831632655246777520861,2466271563903663596975080739551,32470161148251430589162,2228553225847625515833628431084,2228553227175809090343743525613,116241961710,114096771823,23909826915584906826481,1065678039078857287007594720008810947028783441850045171,33649779844097590301429,35420667275173707649783,36601258895891119215353,23909718829193849737979,83086161844304760257265753474571834110,34684040540910610682624,23041728536384761322409794609124102,23909772878986988360455,32321614270791040504585,37191554706249824998155,32026394321216353145613,37486702611429177889551,3451282950235041280000199636331233682283540324816116888153620850053904,3451291176753442571512062240387972127126444232872467912000691900420882,421299188677952218404164180486473038126101037152591782875436585747,421300393881485412646870836958042293998052928804837119970063061780,421295371660625748208581099603424281696099781862818568885496615701,3451269786801282580616515099436787610593674248909580171802208535221014,3451282950837741150264852339190248069397714110796505240441115324093207,28272909951363928235275522816261892478870733394522897552432163543376106264,3451251684643919728021677522914412210566657637070999283392932811281177,28272909926679953534880643417107837395996808821492845208975437733213147930,3451282953047354520899252424111317556427849327629703952788634716771099,421299188530832643923187966411976564708822507238264519147855450908,3451282950235041280007507367536231212981317294631167453671035493061406,30108185147923100734239,32174472685761461818144,34535655966782998516513,33945143970446965805858,34535655962384952005411,29517817271173190390564,31583672463447323906853,24795162540335207420710,29517817253581004346151,25385530408289024742184,309522645737445879256585001,31436639013189729227562,406215605402765844656952107,372364058473490014717514540,379621450313938522672108333,301051014243997462827766574,3109856503562975099229216084783,4278468278593876283036271448880,4090301392622498481251604566834,115167761203,115168219956,113023030069,475123491568991181428036407,421296175129659851786633522672079295067235489389556885003032236857,421296175129659851786633522672079295067235487323521548747562455866,421296175129659851786633522672079295067243953198459760714342896443,421296175129659851786633522672079295067235485404915893759820272444,421296175129659851786633522672079295067235488504113169464973759293,421296175129659851786633522672079295067235488799261074644326585150,421296175129659851786633522672079295096960558770406960457795408703,421296175129659851786633522672079295067235487618669453926915281728,3451258266662173529785363996280189996171784114497824842493163893330755,3451291178561296911157080254722819690819611756099752514302155242246980,421296175129659851786633522672079295067235485404915931146437432134,421298987491937620107522866810024944667551496543417129496596091720,3451258266662173505836101817729673585515430535861780501772649244824393,3451258266662173505836101817729673585190793135123879100017985918341962,30255578934535570723659,34682797512225863111500,51427534977982488069023116782435093258144093294697146219402063,51427534977982488069023112793939789697702669364858126844466002,51427534977982488069023116782435073436596354893237197736940373,3451243450692669786205694957008556920744130144218123069622309710893913,20528027078161834563482740957778778,421295371660625748208581099603424281696113083293461286779299468126,3451243454509270246951473366678175661518725736016406047515729019704160,3451289533056739598930504159514704662912546385575828806492724642354017,2060145022143449308805405610850,2416739461273719756116578145123,20447046011897116604632826269274981,1897349297326362595115771902400879673795702039660391364902493633396691547290342246,231610021646314120578198759636005942918444348812806538778321699947888098841448,2416739461273719753907621892971,229723062631075843718976364,2436525944407211570107343934317,421299188261113437500024369669340049106877478252497575179210101615,2535592580064181918812093322096,2535573237251068093547565323122,2535573237251068093545686012787,77103986340849304360926145442464535412,23041728506157336133369171758682997,2069153403604909313644324564816465576989558,1257869190129599562512445379447,167497819305010603394005205443912569721,10304612958346393861710747389563772,84415389364680805606876328701983331198,24015403004543045831202720606360447,291384330143556117121471362,24339961177118137820708011818652548,71783180135054858235495241966531974024,24989077562165678022353925388538761,2535534550296548722721964987274,164843825948712902804893973393164374929,680636517184281176642360187802761217315731,421294366539632542261437405356127073653996789937893495272199066521,163513705180270131314024230653755331482,3060313513663706087305293992859,5174273840196140618334971227265175119138001820,82955899805,82955768734,33649959783549092664224,37783490024808610927522,2535573237251068082550569997219,2535534551181992440460926030756,309522350535433726526886821,309522645737421678457885606,28272963854800810794438690074744460598579580010455110543731016331351200679,2535534550886862565077272662953,309522645611320897482625965,4107742508908417966,3451251684643919728024235373798084306780272631179721929096465673524144,2535609509748491449034037269425,2535592584787124932802786137010,32911838036754411623347,309522645467177112707240885,309522645467177110828192694,299849025210844260129280951,231609027700450745297880619918616161358905549550995922543481684117143142962104,36455018197933184127930,51428074512198228983168968622107367797862478014897801923564476,2535592586705766480249178592192,309522645467170511610942401,3109856503562993133419739550658,1897368296895916639445051986055825996849063964624758305226347328099016026977375174,1897358345350518378864346248116234000163915869087833896374205436543798456911565767,168822178809387606603971444087015478217,326702976312435425697340432300685251580876,2535573237251032055952574288845,22067737067318784428360186361942990,736385646435851453441022134830014390995975022057886677,259947093583189105867264983,2535592586705766442870347633624,24015403004543931401038843736167385,362693684952231313743909851,309518217906306064357266397,3060338901991577922423774581726,3050424501049752422387882267615,34387865828215995044832,290175846667452899757822946,3109856503120091105275994412003,2228552018249989541686609056741,2991065034675804242282220557286,3451243450692669786205695224617499303111607842646742341415841922192362,28272963882776196172278698770855808344343605795405423912479979122168075243,2535602259293131190786664993773,2535573237251068093545686471662,2535573237251032038360120005615,28272909951365736040506467222379898129610825499893343916364786773426869234,24988522910625383073479552463049715,309521760167550372834743285,3423140386208715767,73112408130840983329384587631895942137,309521759915285021760066555,421295371660634725116789976998857511520717881983045631402178417660,3451282952444777274238458031619145095948614333106459833527727909934078,309521759573011450078991359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10343501453740546254837832526872397661334827242016619474725046229057167710307800565494247456619561367932562792866918409972385848302203191763279701427260673384349584704911803797227771122192831082400423783762681571155574363471708506967556873233682904540473501142956401997826107024997755131274522525833089789668635441591972657610469431903599512849785856576374366816917305219589481285527363652646699095280388613705428245499432174968244151001478589955219709226773555424800756212169087951320901007239146522175181959760619397979287450484809413027599323277285626827682919876782805915816272776243449891467650745467575779297233517658855390512961044953203580691530711726303931926148594311014992790114786676381995278833268072747246412906103415218292492992654388251554380660662728313549175564997482073255556902800578032460350034957094303702351102120545695159949907258095668094469288150214496636967117779888930708330707469230101531094459964620493587496246755420682297507392230209739764359321863938421119528521676436491699392338455628775519341819460095269978936997164741859596968156213861463439774472123825585831476273601296059180152276252730499311709510100453788868813924989384950272209560558037783708941989307338289859720436648787232349623106737673422789597144343234510357216049304709113120374676866789645796206747844552648705374571263134025351703067382448586888920130987328728399770899107002584692280309804535803068290849505890587553853098337771060231163036818661898756724316738297668290354069020625476427747781203637952089356259709469824207120187425494918561759633012180444461249817957282225031415877090183893292816682008568789440477108869614651678348423943165278350062851467693753447475596683670634356211949560875674958523329745970102816553696975830482241619572143714387068386152311318441821318305607115559671246321995250782713261657413287650267976326409099296493169109724186651181170984154467831014883304571355806606549227788564377799270065681021331480492986009082784070212717982152614819802676857692552709071686472960676781194908071693842312902004814739966510640931357095831946819341410322086181048196623871609780537086920632525449451391877640108748008613727066827192974514664145074216866671957845701163171234696069259822492361305070218999584962113317678227294945566860135166881846154213467686624115160699793032367378374807500956458796764415930099429903936554418841183881320232134219309873021258953204365514066880674847232776396906722393685771015461345102997704353235438951775480516798006084716576512069136495822832545162643617149394502804221937029964060507082906269091305107008546976542159099753450209828714186736524350204604399663123878320217935260747914874451629042249981557996601507946792494311177438239847288367880068000581739602757100908609284637561987909045436576009023429371571357595611151901950465652026566545551244974173072754497633218949155533204720841501486614186780804000743506798390904807631630598142922723075971598415580650875932178425038925477159782895484591397204225095032652237735449484473158004405888594118410791651353282712834673080845610726615118225222592810531297844866894722785785223173626056623672772274729814513643103047243290549423386223236793743269549095945303966889818089443338056347743241538975934605713532091493916024504241725121270637738292298244643205810427520614766642245029618426056407326024908113763219265821568623500877415789394462832594716781146152890675805125453753664281724156804817626813354457241337892816067241417844179605131170099422935755560651613831555709827365304169029284445296528889403817635391655542644066751928957277907536484398008021713710802219633003892289966285417135865729853063706190201501034356391122162679400801938722493104933391791558538807073645127185252445586206)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [17525824341162468728607610947965954,261155133526676654541411332,222466703393909317098968070,233349840089919731243095047,23203690676168195185877944975692809,2535609513438380730910772794378,3451282953449015472178038430331606213024775448871855469065825055314959,24339485792427016597706669793252369,3451289533056739598926484806993701663780747517297811261706578814735378,83086161844304760256977487909752542231,309522645683402684265075736,3050435381382074904257051628569,3451243450692669786205694689366943443387125362554417113332210121741343,3050387024349290319090063021090,3050387024349290319090063152165,36306507388855183971367,23041728506159402168703226862933033,2535592584787124941598610723884,231610021646307536551296919487368638576277052492548649042676274492859850069038,2099763938661282206735015777329,31288416254140858668084,362686601186334227162305590,4413800345921786940,2228552016921805903403476587582,36749301299813494133825,24014927624686742370886763183379527,257528356446190115056555082,357850307612056555664675916,3451289534463104638778703570020141162478575568672308711554322780820558,24015373314535170207209913720804432,34978125583382422361169,34387757689040325973074,4169522301286625155102569796692,149555675508627120747522684244203803735,2535602259293131190783443768408,3451289536471482892093198137207655110799881607985806021949718373766236,231610021646314121181021205591011984242283735412652159246588921050029850793054,4090301392622498481252409873503,83086161844304760256959469112122807392,411053226980487224038823011,33797822254624552359014,276871759909884328860095591,34387757706632512017512,299847400960540079474611306,362693684952237913229595756,22717170333583424771511195684869230,37192960029470452225136,3050406367162404153155515978865,39881383658228796870685496806610441331,3060255481682175350000681489524,80808285301,51427534977982488069023120105505062884375532972222606312641662,421295974385024919519473285745155366781672436355267203618038518912,37783417916627104863361,37783417958408547636354,37635411574486292731011,309522645467177113512547460,28272869506508619188043899009083872553160735580268164725024290784397923461,272040041290279719398937734,276872497851709278186280072,309522645521233511772427401,3451282952444581078883689852186675519159114068219941040274204663911566,301055737187024657055356047,251485055405562098671162512,3367348035571725408464978875537,3050387024349236258299932611731,10304612958345950833597208045687956,20608176124192823071773857920717973,19960169089388443691848181800866966,252582202588480234453816423091140695191,83085512351595613066579389929799947416,83081780358507099588829801397086459033,1393956763190456577578779753760967287248027,2228535088418015971499210839197,309522350283243140362933406,2535607095586705494857716995231,28485195987986680091808,2535602251470612715264715297953,281713808976377404467909795,3451250039541293080305326974741951317415680076052857866825289882834084,2535592584787124932802786137253,28272963879486593128392086767184918081658925299095868325677648297390412966,28272734695254139940440649443553555730518845977187312125506588485914367144,309521760131528175302448298,2416740668871193653455987446955,421295974262401322238143305234642139565636180552497802052637725868,308304569071606643158717613,2535609513438380704520614155438,3050356800170584100455439963311,61151628056158386069895997406646703280,309522645611292308568741041,4169484819863274087598871450802,276871169560024181851690163,231611678213731868733906945917661979187881086801499740509254170609960767886516,2258198499187486286597552510133,291385954105731089848112312,2535592580064181927614629778617,2535609513438380717723344639163,2535609513881156653874959258815,2535592584787088904016773518528,3451282953047354520907290906134979872753666825313527127125234268673218,304684285785520993186747587,2436547711122496689609221280964,309522350085040771729626310,2535602259293131206179828700359,301050276284162521898816716,421294366539632542261437340010613213214943841627275712707850245325,2535607095586705494845100037326,231612340970130409393125570053900874922456674810442682470715979242361597105365,2535602251470702804853476201692,23042055352555132608752573768668437,2535534551182082527852274128210,6277775265867002938113173354226205507216750800138217559411,309521760167611957567559029,28272990839433863273213119815491259664582805290409844204710680898032276857,309522645521213707139388794,309522350535468914121020796,309522350535444721643165065,309522350535468915193943434,51427534977982488069023112793777173855443675443283108439627229,3451282952444581019018755820846912018094674002267519693144763552142815,2535602259293131190792571590112,3451289531248149562641512903570971676782263339721268383711693306697215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 28472474357853696854288297340397471527078288323586161671571916424053117102091241348318170910986477252610231509589953932816145003034203796541420086944790972574133640190047043234472585662759557286694581493009268787338362037139179908824706143230399652442145479046350392050009252918551764435374047747205456428819568795001762793468697415167645309968233720571254261211825918909838947781951434606593455738028034867283139937110640538693091598281148947916030705326094952951829302249855410897504875397080181977252814846293191372359724951897824893698396504396528368019924246994597284241705414171675799719308459399581452371745189853700005937606417692466719645748200736593756575046148444197521891276024251082596668970736858575390264651389493772965089583862884450052538077265478770429862560978907755301398770600561815587906091583975951600605252155642024286775414438281730417441701372194440227464751807762353384101376575129395448983288849554881157545749339214708023567584271118187221622442918233701388390398007127307555595429415981396294251092680219808090678751441759659888452330348395198192577570438232363467667091014207650063421852336373605688782498409208272101283520336020742509008723177092705797993656209599893778322802845087658467921191220469009314742709490464960317110140125379972445856098823026743003165283035308904573415542281623217402428979289714372979616833140096579244946228023617629773530712099942210039701772099273022435182855642134244771511655097341455553191570019414945264842818887328823205864981865671911253343837822999049407707429656455118015101328414354787689502184682195993372584661846541381577908595858062614703880227162572634111191364414137173014741915582335028932252080519834579029007061846572200587014939505040071512413943445243802325036559614242789498203689951580026367764398154601565552447636362179454700571956591819456391429244816309459168455430251511538312066893689892396168315671645157260091252881606289489889301388180285953513838878576360008074491421903348154455129181631898876334331323052256460764190868601510481131872912662539645709612861409411164262967024838388248625669586764160792686895204390561797661211112754175846777310101139372487295714645139367618191779913798069813693932444535863946748810094888097283129962356676652236116087957639329474281759280793338610695610662337958004487474012718262811495933708752297919321975589994821837601201109899019904978838231835124123179131100111669421422576442009889133484086475289390902345153995699693783393086043781991315594960173258881741832237104244066408105882663232560043131923198446004584354273732141623750551388192499426262340353085507235278785008632946148181076678779445092400428755275679971106558373602594081637461047677937493474809978936586258850059622777500959261100447025386583046737388337130939088195475246898802578714523651335773229730635568400716017988122711050832166429641698915141025633093950449051222871952634865335871019453576520670762209438696395237666851707139557452074356431763306709405264907597425453106859208852930774784340955859925080342274288315504593975152364170133446846421447655949841304090868826001495522328879983933652562044565997249744205724756251749621391856372202991856076104240244892103123662762965244078996245911386442197468039903707633023655904447623761229477880562909954402988155109502052902975793427192383646635728241418262760013351063820075812389492647425528481273396260436688322989198491826320363457629214)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2535592584786602453677386995201,22067737067318341706502417332704814,80808023599,3451282952444777274239554157847143273137267096733505802986494358361709,28272963866321753200875139645604996403024815695970335495552840029640234657,3451282950636873894724805448133173217258802209005585762636580650915495,2693850619857224027070871639722,309521759915375181712627372,3050406367162458202950262363822,3050387024349236269293706843824,2773169452988929417928004310708,1897341152161178275671138639315391244649814344931347539387774000484466712989865655,3119711666549271614484414109368,295010370147117773816501949,2535602256193555731454431827647,3451289536070140762743174654197377029683944215124398923965285014607552,23204007592449162097017086804530881,233349692191672781339006662,2535573237251032053753551034067,1897341152161178275671138639315391244649792564200840640823943029437576906390247220,5298050814461640352194329901939364049977922734070205751374580554831669,1897341152161178275671138639315391244649814344930779612069517688352235456888444726,1897341152161178275671138639315391244649814352907121241519927802992269044052334391,51428221664703995379523270107953408701292933927078748398458696,290168910709783553533024074,231610021646266394919577390034207588194262952183652660937198737749267473504075,305886717522460378378934092,297429254335577019732662094,2466273990020326920764349257551,664292329748109851069134687919590429300560,411052931922660649335396177,664292329748109851069134687923989281118034,229719520423795522978682707,421295371660634732424521181996388209297687697033611148816821426006,309521760167576760308504407,3451282950636898414653459302354906950811236613952523662462535588550493,299840169314346648615556959,1897341152161205238909417874199058137288890358438938274000528694947764612671379300,304675872592813961407403878,4169533181028651826599611373415,2535573237251068093547833956200,231610242596568551149484493149181397990441309194042981671672265450737720268652,36749301304219057395565,2307781390870665064049204205429,31436548934595548845943,2228535091960331296396007839608,4107678717906163578,309521760167611957566510971,275657519067782373536700284,1339504275108472125648408396882977426872202,170159439540719243954933715500971595661,37783526016212301485968,1897348393253088263489895019551266437276056278720427740077579124672318057925744529,51428123552052978929942635817921770070359232825256257367480210,28272909954654937472544521317902544040676011057325436829736565075174397844,93181702658770405382848624351819680917133873485718,28272882986481550979800897281396160355571203042163649124593250096301119383,2535592584787088897419703752600,127328713121167044425478997953773533834663207014609662760281773056355250198740684004824987,2535602251470738844647759026079,2535609512109836822241314641826,309522645521220304209156003,51428221631771978985546034652069778365696928645171620407580580,51428221679669772145791715990359141388307672048355497638533029,51428221643751907906747445872585382939472300557291299462354854,51428221661710840026269580931472262163889986302823398550443943,36749967916137334839208,28485069849815329576873,27451998048305802024874,2535602256193159359715667908523,372356974671531139325007788,272037974534283957713115053,421299188604413393665440784440305160248250344886652947695026476974,309521760167592156693436335,2535592584786602458078922708912,421300393930582149040676333838005779424103683162266496376629008305,309513494891216874286913458,1881891329073755308344841181107,51428123599955156728904781056149482996682434713389271431944116,3451282951440391968695921943479368010080165189212620621961031997888438,231610021646307535747558169163215044605152090240719130656493524676105600931768,2387028899740394648785576531897,3451282953047575200257137112106921158399758972152145051222229155485629,28272909951365736040506467222379898129610825529607534440577856462381815744,2535592580064145890018564511683,10884026937243897532069148304969246812118620102,421300393636286132685085987609769901570588836673198249732788361164,36602447800010035337165,290164629966042624360224718,309522350535431527503632335,309522350427358332196886481,51428123552052978840728763994053425762538090972042574248712146,421299188236593500076937305607172880691817883547749212153696917461,231610794709309764704846705855357937413496128077004670136844242749920277075929,25477222246514202538200337923610587,207957673241447123949754332,3451282953449015472178038430331606878855836763419441001756468112693213,3451282953649980819409341280793033354154132567899872354190275742963678,1990845768713845480738013845478,6277856098236370711731347950891473646248666525718797621225,276875449258699078823483370,10884026937243897532080031589239174628882159597,3451269785193461708169007088623955772943110595650730702199378813032445,15543159565111446559656724464690788572612069908244843347760671284375503272829778827263]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3404395558535621405152237669689649851368775821973948596018113299942670993635284921750191329891824443189976127204345223987495411355957115564970031109103247295710896757398511882955338265024816091004082584316630760611902293938431402427314175824529375954843074970902869444614560711134328302149672263673456779570472427524754235381916459398139406639939768601809578014527432875805275178605514840787953350743924410681502441626677594972366605481432545693549519660985593575075794603578017581209815029215660099146192128568755766643019781639271257663101636611281592155827568377414363540740317772879722357777899907062607906891814366351421757551023477184696263298561317574172915122624311726815764661108687102876362776036646420957697049812306122694511724652974407672459438114355148244302363139069873821550094545171716702795113922770107892385781320773329875097784025203273385219937581422692386192270491630182888960340442681743926673078456416307167838263286265660970247765342085543747064804705637389944767170298493110675314066430471925622862812259977547629006785813592174504958482463645576375550799388917216986900079701791908853322217471815020259566334640613186304721327717273881771529821583408549438183988818936233932171969277647723977774102690482978070304585985410249635345075775686982368125939209798298300961984903607650140779153517580971809881428570583684147868832715932765193586875370912158282953390810072269313697173611730118460775712355303391856816122800392443900340759487922640479335853166704441040345512483193360656002240486306781692865696974158025407293910499013061661167029632439434436631780138024917351291692913953184528860251684921973474552393213669373656955025712277966451477742816383181995426904603989897791048360834118980313458106783186335600494520055903484765540991222622736783282742505140390212277327084955109583444447262487877857285763925343120184652919534877693875978454195136996755637755977920457199150280474235594664084026602606060315212109956002599072648664125372975842817874945829184530463944633331953893837785951465987166231339788857008702970194382980992913221335072496469522332680799576344684350345904242924894607185921814712873582097126748831420614461611447889483030554379278412038909862727290278018419535273133314302151851247135500503408376125157180021320470812241511571209463075668130003668913119528389778201646708497269357743108718093835577372152732031313918259477876815024268593099098764769627026945410132911860364529365619051272624155890119727953502038028870916906661262279893207596953572668523340919159656366146300341186497613325477913571001961957929141082945377479734946578628368635736704868033531812638493218053923249005606116971525551271908313730951069076779058140751126281386836179052928605023715629946462051582263451518999149398017062678684495112899353983409578391534974611619208712881763514899177594572964731785229814335707840251878043049205307684414879537152146635923095470156793408057893809316819157402481585494220548180279962827033445519456481506995628390580234480881841156458364449093350013534002156811383338347249790361631981414771253632706231565186461201635693235920105704671972258855004760805120591443930833937719237879278189090237999361108701488238688795442079597565607456834136303764483633936664613849199184086285353767672440880224922744179928443156938295234626353386182050805233108123885)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1633520197175838438906358083278916075558913,1897355630148237606479810293055789352091726113993014045386932067636181775284082706,259947093583189105867462675,24339961226686310358480019850041366,28272950379763990204476515516325269439521936166385765516968616938880014360,15416473547005324375427447540619294,421294366539632542261482023177419291143495855903216894886089234473,275661652922010084656322606,290168762757412023031863343,2535592580064181918811824887859,127329805991010831144005742125279988334187878002914387301202837335508195717152763705989176,93547479481507398039365020717287425606234222827584,2535573237251032053748984485955,2535592584786602444881293973572,2535534550296548722723575601222,5442013464301227563433993512403014267075598415,309522645683363088960821329,10013482308692044007033023485875036329641741259954680557306851138331923737071082670572813263870038,170161874024088945641483228468768184412,1897361963742879101794871267064237582263435313312867671320229994019308722885400687,84415389364680805607074517873792260209,664272391165903886100738620193052010518644,3451243450692669786205694689366943442656938807362705741054054274439285,2069076316738061162920179743891668497995894,309522350535479910310221943,25070088303933818263084100803041400,373576821215865376798578809,304682957223349409549293691,37191986864873718847613,1328614575402259205255085142789941920667774,3451282952444581019018755820846912018094703716458043906214452507089024,297423793991242609478178952,421300393930525267396728396753414240056013974393708463881983006857,3451278015931056282739664400785546645741946197059303852089598523906187,309521759789182032632649868,309522645737386494085798029,2139393737577238715814478747790,28272586359593887224217842029222901861675463776441687833626763534286100627,279289906697023172663285909,2535609513438290658918225647766,3109856503562993133414639048857,309521760167556972321347988,37783417923224175548823,259947536305046874896701882,421297581200373743672974492668552691674400253882735380029972060661,6277775265867002938113173273096567092610069110949503998454,20771574454571847336571547723536887,1355848463355920025909220346250006740277753,3451282949229920277817344283765028157988836550019075085971718163831292,309521760077513567076325886,2416744296976998177235921967615]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 52009886328494357903961320406485453970690262279998096905669321986705733034855740322392439229332238292590424520227797248929806026839594889186792160126780319710023190754361929053360613845404632789406916627028070342895467385355831201384383708413476433808004037030359906671380976269941950580994938378504935249985551788351706954872555296320040703550966796453965963734002662011398523408994155048339309140869289469509573661477433436107475749323597784708523846958023678277269240287376329211817269020793798634720675055357725741155666239961161824236267689233270696010150773992037228034206079521776973117952422402405666712050024724709091567227678929466846296661914638291633830407792674103650634303036284772283649651111334499300566752062353087875206461360238928072386385430526646327399205751341924112158145420641116810551099068478730486052680171154851529340759322283897226103779977700946352616003168726225540075354768154399052205593457796491108137500018026250282924893795255265105876779743803466393426595465554916353561959977641062104460070189877203236581076432560024680700420237025291467954750096704280096613734682928564059353882069747059274537129888491765681770065561796263422310227139887403163724935104741625763866459979756851552585420159601386504365565771815809507332649496228124398829258656156393017604197509509310647331188635024796857233471465468205900499552294325711094635521620482326413581113378555467341129954490030124937890102003478468161287745120584923722359064109090988592804875366274618515037813506215536114101234669820846954880689801894554351465725465284769249116149793096290099459285809307152564889631627551130921196783773668428017617320838501341226266583136743639176251202502359540208854667346067030632705481631770697952662476889080806033076687550891698498067607834165255464132325364070386711088510674994503354476444629137184953803687547444028569090626458003970653798686870154270054446647477519714939458540680019280070876343035923564583372462479868530465781974517115359574062774443309835323194322474231979464970767421027432686819608142081526898637680773145158314139339220349093806915012891449734062977556738468818437946944753680681934451004115406502667762950469541814702445219807786828944068845553426248565720742001812839857311153139244925166265890055727727830720515598525887610451957617632460214834717432581911551198144237085231937294683492689995787201158779292764825415433773018989080884872217502710512807021327256263720510774262678850694504836918473753742056966597070314401199908977542025475629139415003884709292170291857796154365511218626901654921015141527276080507617052869317005076569496371405976789177807142208861046323733501505372021203645431534095748398617513657452296041107792563395298176896077855188570541440080592978780511976229287449648871384891676203836571403732841381007233385554666388740978602459797464228597565579189754351320311159025603430153568831395326313770191848251804129143561237764260180125490642927948003429366380852401071419933730714139893267718630634716010316610263688365316835969169874451538007862143627093099000)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28272963839984841217159273706588683221103001577768676360672221021632109187,2693854246192123169167184009863,51428221643751907906747445872585333407358306500146803392813707,3109858920971676286937010707087,6277775265867002938113172948488881751354794948000746478224,3050435389646270299072333748890,309522350535433719815772917,51428221664703995379523270107953359169178939869934252328917750,2535609513438434796097339104007,421294366539632542261437410793333947023281133156690785018921786299,30107896884559181421500,275659882268902548737268669,34535655960183508999102,421296777731351614177836721693488696170659548078372739731036216255,421294366539632542261437410793333947092633580650523216884290984896,421297581494720654631144669261894335978628859771686033805068377025,51427927392623748006954894125309431965672070781249941194841026,51427534977982488069023118776277067115175695723388133117434819,421297581494708674702223467850673820374055084399773914126013602756,421297581494738613563264191396953222857853277457431565904156466117,51428221631771978985546034652069728833582934588027124338039750,51428221679669772145791715990359091856193677991211001568992199,51428221661710840026269580931472212631775992245678902480903112,290175845820747581702446028,51427534977982488069028567282399815809782930612666056523553743,51427633153479901756294089323004737659967242710121637963799504,421297581200373743672974498123040421424813370641159560220621315025,34977837320018503048146,2069076316737595693837745466247297751227347,304684285785520993182587860,231611126127934138563632783152986758419841880213685131787682624883458313198550,309521760167550375250664408,2466273990020272877568820812761,2535592584786602442682270522331,28272586348074350888597050895026195714619644942884945213435030397293566940,653316736791496781223591788588061927652001589120970851306708048861,646734718562211957054971911857832525632070646248804408602150214622,28272586348074350888597050895026195714619969501057520600572440866784943071,28272586348074350888597050895026195714619969619916695975028117902558403552,309522350283243140362935265,3109777922941762106782305393634,162184314865784846490311425783475117030,309522350157142350796561383,51427535034854266747109195093485290873621887509366450145893356,309513494891214673652784109,83085188219282875150287780710198844398,301050276248127121098677232,51427534977982488069028567281831789485338728428528222249851889,2535609512109944928430023744498,170159439540719243955059816290536004597,421300393734365845473625827881075463553602583529443778982623222781,8544958633397131060117319925385161857826233044168262832791905988352195870458571848650997759908863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 175671418426303267975247548686606290575382538268600124352286297431620424495759235975936076770618959591187341205241737415639647731845105843144727736898511655743653225886274668778769048546830259730799567817339239784067449634818198847594751878823608766396081479309398616961760280775889078193468887480055920676432470906753718959887059241685879961002426976760023041348203964133338069996222613061808226171005937544889296354498620626256280644938587177446238695510906630783153623726697965612222133049209823813365635308464265590285547736100787123101338619941200833783511287125016435239164028620025708310906929642641389993129090176745813326223147684618963813172330970714569563851852047089094762120310749139951647541870117593130043177520058406049590312803739097465203678453651224966845201753344803244512145338909191244374342508418999803900099953579293706966674224221721040160024763750979931681940841505950274956028761214907351265147400384043824404253397785487563133434768629483209561999212832439740232452912566963826946555949426289256529904282077438501718067755579843359111979656024094400319059377893123040507041895810346184794530493924641748277340993331349317150559798043133927589865760975584665729047586553786885352784490867652459144106768577699866577627315635809932325590523588154639916216106123023205093772158918069559320796340482348312461778383760472094176050006969980003096358789682220246411694554548872663800765016495751785239113541859217740333540808972062075230698388792461458401092326872503805967232997247724592919339065641803814160879350485498876419282999090852862662595658855460114357879037849917297850546498565233130711436433855678006026848884697755578571823029238184989107987710911204249920336247051191179593587760976992294243012992999136783540142344754483314475036851495199504257982472077463303844548016324456895001327476467534550600306252887027005488893111528715583170063659656395953353810833013338302765975549330722098677197753258942953241352491988516904028545158371448184488782646583216955794642116797581747985091268969758719742301243198130303588915129078568520051542500527878809161891851369993388749956668062606933096125361210306262562011876277990001071101682976730627982890159510177113110688969578104308500565868308631716430429876301242015632272045396393927334195953594028206471010247798390605434160716701998926810504785829200536177694437332746027605348244417982333617112401653904801535835068199177757897499152130637363236299871581738284644584885658012118408858674894000814626316480540601342837503319820146110600008258836510168286589356622637782908470675335832218606189349923139328356635689318051761603234480028807592665635019139783948230956596444296560116188960171328539491934964141294219556254332600545265143394977692471842311760300632111035061611506590340557924448340038732597896173408784835269472332516388718576639941817673488900873618619975150566038293214159263351889805333576241860854834532031141216984044733358091078360704203736448430449073193603578956093014642130350971870279962223074524575816120843507644402781908749801009763227396824291846989898787251905635207721694987567176)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [154871938216955635849167853213209369607,1897355631031715111424509150536962609057920077168109775823032559293870372748696585,38483072517260613641215695299232487083575945799513026783831735761468036854399367845667345487783091102991692373041,51428099032124324986507030259446216922887085411417402014342247,380819455408833543547952235,309522350427393520863943789,2535602258554342601146195549295,2535592586705766480248910158960,5441882780582800120676116861285351378241002609,421299188530832651596294580742231937232568272836088495145426525303,421299188530832653423171627405860584987174313731442269715342204027,3451282949230557810928852144432576791142134841389603038853232564542588,421299188530832643923187966411976077930992022402079443617676434571,24339891873029890508270741239012493,19797889998264751588655474400468110,309520579431856258723257488,1897341152161178275671138639324383864804217897975393438901297908726865619281648819,421295371660625748208581099603424281696099783781279952551289986228,421295371660625748208581099603424281696099781715244616295820205237,421295371660625748208581099603424281696108247590182828262600645814,3451251684643846129324696367951251716628123942835629324711880934988984,421297581347601082708019338859493021441538332766910306969898097853,37783489987423336537278,280504588657459513487662272,379611415068972046080711873,4300346259356952653089405051280578,231610794695829785947242467413671321493580402443793822440533116158327022066883,588061104027466789758089083147088388431045,39881383658228796870613430416479362246,3451282953047526160410790888972668178670118327913116636243985448213710,20771574415885778351016849696070867,128285918066809520946887028202214563029,2387028900330852615120488766689,421294366539632542261437340010613456702911215322657529273307274510,1897366487865364693046207060961599395225839485763785401430355134403126167874739518,34387865828215995047294,309521759789248006552526218,421294366539632542261437340010613213214943841627275747895444151721,3451282949229920277817344283765028158475653995796898127929878141377973,170161386622325797869040726342818667962,231611678173282068473708538651755143242160224946335538931446763327099379817956,38483090876450180185066734550333727532325690328813771466311193072890128800633553294859027471699598133007871679999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 134665571774527678364334636879796332175508904567937401336050757021845677539880874289256685055684694025240716385605465373052923012120378676361146147898135245546496146087329856294551481547679509359932595894872655525477932090002295720790357409540733800481568152569796710151135604094344967903199039656035898589089945225737365718553023388655251805771804142094536988697759869192493315103084501051810223065312076619509406345724341941434569818098567005861475857660969454146577488203651490353177720188797313507331110107352441838706104196235957798289500682007671248158883092628842676029878202632721983622101355115995240137058632408066971293109135575385836035466634060961740658864373429367168376391860912522592126127235170320591681949661997496661767258023092684392180776409223754960750080620704737327380399799962169922454892386084506800242614629148470375061346171979527471916926953248620218955111837063677472861965233494233698502979189972289748673655030439212985542951755122754670445786163058124060833280446880826883713329370365696931346374678050715019371077881533898584972558820608244054060369644822079761904403621551104754083676967413067539202196501055849826097266920652462488849347664522809003347724871839628707085488984704130781270829362130485494140607997167729355489868215502740083707393077896964855582728012660161224705839586178282448040488199564677076561413121490244884474494808470705350203259129347250252266300872902543870085340249215253170447153984701787171010162737903470726544736445146330965600461542690229823154063613298670457296334035961273399653252644115568496955515476373291726030770231065696217397702920083213700879938626810280653436373145194518313691495620528171328320472500310004180656406513591525007387614063346240641860130541007436960609213192009596192905837525209148344561462086386900904407598518331736906160697729188373518569185040125457678973141869227168919097697293518274940188702845817882800834467638491429695968180316055755841152679170861401284014182646548046851278838829916029515529004598366383420164848485852881903714142692621521716020435388481684014552988475093095271317590846124373169989827536756436874757567297968555353532531168218329479096790498847598017787565620643623581569093442735515607348160563015925612741032299925385939013536170856396099737565743537734003045236813771545216029299272915930138868537513513476322849734610385196829737794125000090338521008328730473080142976889105508613146072760208099616069564915030009769604651421395955288139431394741665873917931173797902521065984102060686910156390883395541490151872083730269166606851413413937928870875960338475505894063339310025210241848518510238031174450428701702570412470914768003200329919646973056752225633512631349462638644403492049765045696011422470977803399728984020555512310743751357730398117923092686743995428856102476502764578664260308511186581469416367939585343319658459229236435276677184913931635320608694825718041139307846450593687778369025836638653413146103092073548006021902070272141164541218569859498788)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1257849847316485728441354591766,83083646369913287367029703097401122390,309521759915375184396983920,51427534977982488069023121435301085009451643715140087951826546,51427534977982488069023112794264308253777324417392054773915251,3451269786600415325084872065812707800510130766012286252567673837624952,170161387176930189171688992230809017981,104510035373382395821664052612957919237990045490827,51428221631767594257615698928182033740279145624266359647936140,299834856075436534088900237,1524632498217169290331974388503337180470926,18499657307960841639601579058699920,19311171596153290128352622249680531,20771574415885483113035278138187412,280504588423245939216588438,51427657673416229029367810010183628136730930150956904456560281,309520579377813059704200860,421295170793307355187561179734054810999626861458253603112005574302,51428123617914089160664572813290165786877567759571798742441632,6277841126977322873921993240003340795637257304112576241314,421299991999890702975915963137224262997872994222207528144907181735,309521760077504773130821288,51427755753132306126298037435556554573637144214467272187485866,421294366539632542261437410793333947023296849192345775198192967340,51428221688655085639377023756260435610573255250606267978129072,309522350283216752083869362,421297581494708679452103789176108304536030790727693728007794368180,421299992245054069091966850009803049279062170864585284976057949877,421299992073447495782125374649248439154550432088282750659872071351,421299188530856600859186771437883922845289835584032428457049628346,3451282953047575221220916820999734967470389649468069692556717352460013,51427534977982488069023112794020919345785288258290064741375730,51428221688650701134465031047505824556075106401547300180500213,6896603640647778808313998771920632,421299188604413393664459524427651068899883951126420626609015791361,51428221631767594257615698927208359232224390768927792094256900,109983440222614745822390717655264874065014175997710,2773112635984218767575747272464,3451282953449383292073454256872006944564549318088455179543166420164373,421299188530832651231722025460572135323086899544553436521431998234,138255939232536870584416698647663910684,19554471391804572695708851207872288,421297581494720654632259733745739692344050199585123507337119571746,25680461931753281724196,51428123567030448913577193563151861463241879417275142529523550,664292331614111342855971296504038770417641,3451292827279852941474998203033978798277439343909402957263644115509226,28272586382632357171069226238992769314596668321008242657513851753811845099,421294366539632542261437378126226235835372662061079320772689698807,766335470567570539604621535405914663213899582219919352,22068024277871707647563658317733882,6277775265867002938113173841004035996627872677270314196988,110354346587033774409510710776866018016647541661695]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 487308309301337862165155040653212132997077494362245895665256753904154021195161657093584439857990753306873015992024564289443827158956785339173770366985025415723755441776147666657402952207028661119633991657824935625117144425890307150763640530459690647459622674331055979359397247005821275366207295245664445091819642465408357391506133608037114676734625730119911312903162785675716145802204318815645603554655730329704515432985951097579969135915375312897280430876992064335044421825610520944501403580320629468182745898977766454674218793013829841630609219886794890544705278745314361164782045851122262873920831792962982695946135319331087883009145022272950955734665101975544704290696764690670916923653484267091007436258779987596382808018443632285413769377722647260355404310645836559107278346430108767323367023348178816412314468444764618718762675566039731076270337509809380262919120645223964454198276592428380002911814904557864006377393621992846266399901393631294287175376845364884883149032909659423238206203375417698910013289834210313031086340175519465982379787140883313980621884204169812567765124808172172713054549517930551837046978900864976837449069928912383736125307819455287604357929197198682683102259188821590190744545201169636354610713486474110876083074725296751656858022626710803269231153382591231971173505430735183724860977561194125580490410354859556791344208374302332241208970853605543199098470140361007736806645634829823521246443661104803468301531542153836175314784223386060937061614649110600428063297947794657182628986832367097785806463039538795157901416167467025327333340180893549009150242466662568577569612635379052855041965395872830734740157003702344070332954422517368005570724751062801918536888422028383179442961032145383320946849287075676067098228040495887600995295884786934424146837033742231344800838724509989599342001771852521017820864437030581773979413231524370486622628261253129376847809115440140400703980853754880439916582448377865357797582053033008984024068107333929790173497660863309406055760034816150654618837139259019890071849688321828489342003076954920238575227536323084345613048689686193881439924029552080266722403471779175136276498000899949927047838382107984024151797421993429248039379330855548589545872832559132401996674711307245482740535869164223565478329255606503216447837157613211987760626224079684418999784343653936100029232872042775244002612752242741860465888182177454974152134553735788036436985086940152059889761199642594612127786621984143159312446984394253847896225302637804883013009064489035706091429528855519904570351872817405998214515674894073644575927489291700365094215796469661140313957894379549136883429161646663769990461710890579518952912037193705116595512478994746813236336936201625054315513000473389334480357335247750004583454767545209692338718839591277206527524128766762470274571836367419485139456189255791668448518065798310932565796170866084005297656689581127006554880749753504339071612818960152521482194331238738694341776829921253407513612334316305477220781614970332224249292700536408935969957800502353361459858493861040589649940525489676101859233718892432)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [83083646369913287366921568327295606791,23042055352555133149195526585753609,309522350517445710927601674,51427535037847422100362884271021241591344119619753620037083159,4868362669401098509501331524853790,3451243454710137502483847151191703643551790502723974937158825527910431,1012799968594455533824759821661946633953317,51428123599955156728904781056149354236405926391944565213798452,473915451301185078440501305,3451282952444581099843085056167496619393855490146989348303914765557843,3451287888958424717928661393123624485906796718785100289429677424943233,421299188604440332062638807630239399218720577655038924757647925394,51428123599955156728904781056149354236406516831982262181339431,2535602258554342612147755262249,3451292827079255405155258964135742144384983894785473812573983255470379,421299188530841635081483844469744405732313766778654882659992248725,83083646350105037369868089911143211414,421299188530841635081483844469744405732313766778654858467515048376,421299188530841635081483844469744405732313766778654988213108515291,3451282952444581019018755820846903377139106115587582540584290909856225,3451282952444654674587515653896146171759114407675067961601014316835307,231611678281126798083857844115187543564703047516786435799050536820753327628792,8544962707468415699492067860069264152932987070017297589579489990498348287525302662229983983608319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 138752764619179926565920053252341357522398802767627645798837342445054716693847334089023288115188211066999158331419757185393118476553297536781173647015670167424662326862099929331267053756559444083814898360161675254836739201200584027987722420701970373542899556527056239784027470750144474261889616731781856044171407924773011421965666947597328407618364967351943493237744016009841132514794116675147385805959553371640809950221792686579154954293952790766555925467052319724183946104074469382208057682360001763351817446998041354109008956416207161886800601652421297326810348928925122097180929420129812894707804991613287473613252193357454000364102712780620185815616704662172970457985400471807890966908546122177886114378678790115160042570834879130491801000834017314844278775157756485468542778382718086390198022437950003067382401057711064202391925905135417566996673898485542331758958037345177418667789972084798986183884032549049695274697903132344134018011457745957314447962335379432447639161759059075892386111879041617060412750387676417604109298614023142969352722324750866780815549387938912001478613330835789814102261566591641619678072777509949050280883844853547107449029336997592170571598057122302909378558841818460470528407534103986727098862540842811698975889921603783458869508986420315860148563987710158206188005997089282166770970483407973041295609693578450958265012278110166055969281552300296344876541011857499108699169933107958049354788896200063262783819383820068933070960164398981563571489461169755220424103462178905594176953636948697486341002294315720039670150087599806476001805972375483383898506160952840886203253658908739551898805782102371893427265576751054956678386062310564416278246285839804821617561762343895414676517865306537803965928704957389657771578587528482785836028651725480870435320510461327576798275260511565594399792195904143959782936842564761732653533154420512523132407691132873460223951309648024784513208987330249865715834198136630549753764187547533064669351228844528180540458988422759257890084618156409198109831551332563422385069233226941657577862121049807943543285607482415205001957246112295368880479551170137305923735680090366095458072520619024348041154757655540918528876211451745468601547939591365940061551074044359741166623925521399857605204413939807030620852747450283608966950250786468826513677331567960086516516971114215303868812304039653759405734076619082894598725640411505070873826359364906688034347232240100126072793903921229836636575676790582920616519226767678428949404035832432532924024115289606978845645760325484068574387545074622765650308498716242136223072823631764967638228313482349356605723173278479915035320418839324125141333597062545518624553655210148265514346402324364608208201842452557932761591152910967553381166884242140301488998059630380617483408657401931212688142154315543398283329510954039288906013200628621599297612330146651653073058689074823764545295980503143432665566238219727544925289006706544017210625050)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51427534977982488069023112793777490782610288131824284062196353,51428221709601326168972226041669474688562856037083909932884610,421294367030046081846172747948206011175755676601831531427786564230,766338758946254534136187493696788274850693808068141709,421296978868443108321996880359905599127102850787442576446010073744,421296978868422150023142145879332828735680491109869955459360662161,6277775265867002938113173678744759165643477589894529720980,6277775265867002938113173678814098320266100818788985250453,6277859085909130158400353872950239159367380703693828432537,6277775271713589344926896043211061671360936904515201704603,6277775271713232505779800728032452549658262554737921401501,6277775265867092151984997871478864004483494585945155347107,51427534977982488069028567281831829112718169576457939943596708,51427682205321523113869303734431845837680295327204689220379304,6277775265867002938113173516485482341300198898497498292906,51427829312918267198319620349714940330138256110625727116649134,51428221667697151847841443129790871127921700931663134228128431,51427534977982488069028567282399815814623946697682523230479024,51427534977983218909061103228985915248951469230756452845396662,372367600248352166950609621,421299790740184599784603362866429336185087121477814513412386759387,51427535058807913430571704213220892941347594543007154226242269,6277775265867002938113173435355843921823432506925560799968,3451258268068415975967470233932675022241558724996966886472331431944931,3451243452098863186550029544582873762979512623273385853736212451205860,6277859087372059070647881576243326831952918273942895895273,6277856092753776904711177391803701757010196523424343302890,51427534977982488069023120770119060767162062867209103055168243,6277859085909130158400353873078999435875702185783441924899,51427608633551247902072355588397499069864135247025369663841158,51427534977982488069028567281831789495010134985445255647503239,6277775265867002938113173435355843925217777676811729019788,6277775265867002938113172948459156686696455620137285755789,421294367275245368384714965276900579892500969312124342710446236558,421294367128125796461589634874499265286071287684725386980820427663,231609027363425082479387076856497732817554392935839873234890680896330950157200,2831116607474696753696657722829118747462656230547857973158747677121734022794224534,2535602258997640941664203482007,421295170793367223044818812501711987455158272114038750779880154009,51427534977982488069023121434733058685007441531002253678125978,51427534977982488069023112793777391742570260224358357886477211,81090372511488200884540973494251103132,51428172621853532317826113464367343821883002034007252321346461,6277841126977010636265294986071014742567223151854456054687,51428221709601325678328607755170557230224039821744759764853665,51427534977983584284470435289452431170382054490942320795362212,6277775265867136753475394932725147073116134783464315462565,51427535067788475616560769919852985317178170722938741867848615,51427878352766440298511426658042303878949867206186713024996265,51427878382709686067165308661738130962519747236095793069728682,421296978598693949883921001278657181435703854903083599192786903979,3451284598953793472741965362510264197270209772566141123987531375748013,421295371660652686606760382806012612014936407210845246316717450160,231609027363425082479387040932054818345178905946591982432897682382062940365746,51427534977982488069023112793777243189765546302997740523529139,51427534977982488069023112793777173855444708569050824592761780,6277775265867002938113172948459127667900893304314173170613,51427534977982488069023112793777243189765546303024128802595767,516739858533836679724729346435801835807768827355175030432088368056,31585842526364312561087648520469002722822844358271324577447700685252142009,6277775265867002938113172948459127667900569027548816122810,51427534977982488069023112793777173855442347061510627737969595,31585842526364312561087648520469002722822844041333285749958819997647578045,28272586348074350888597050895026233831562788143546135003267686304072737727,231609027363425082479387040932054595294169446174597274772491413527603622880192,231609027363425082479387040932054818345181566349922691450059050873022248002497,231609027363425082479387040932054818345181566349922691450059050866424104494018,34677824889726485137858419146769110128844660382636632751359869438422262723,4233132921109190080304982806002088638937242233693593741222076094522308,516739858533836679724729346435801835738434505927001140377190048709,3451243450692669786205694689334257059516902265331717350321875648947142,31585842526364312561087648520469002722822844358271327234049089666154013639,31364986643267014519889736332876137911668128076022652498732994282017039304,28272586348074350888597050895026195714618265471617507372211881986487133129,28272586348074350888597050895026195714616237230646260692093213301650531274,231609027363425082479387040932054818345178905702975283803849752012679874913227,149709837178064283661204354659926344561302706825032079359421225042489079524341589490967500,231609027363425082479387040932054818345178905702955475553852698512276174316493,3451250039138970028092970509095708210133644978272252590826135015564244,1393946130340214332373554938078058736034775,3451243455313254247448364359150144986867328511405642500077916636750809,28272761650264292806076703635836374228038591544752634395858600702702953439,421298585536729229408136782173220079158694168263204615936078160864,421299790740184600515443400856198713548203852535118844628187390946,421299389324528390335409743956036963273102492879257468680704795621,31364986643267014519889736332876137908344408534421629783071566648691565544,421299991607505983403214866633344953089821763400327154480416990187,231609027363425082479387040932054595294168116946601489856618563763736454505453,45610191103042738177155072432615918446856850737636842475839749876941235184,28272586348074350888597050895026233831562463417049983080996734040430650356,3451281303725362956611302128768623011284557417521277307613760123741177,135287463322180471038698269463668540192400244295992232149128731758532985663312928090366971,421294367250725440461700781532936972847529941127316246237006439420,51428221664703995379523270107953359169178939869951844514964478,3451284595940465784901790971426623089008547286343592737163278466065407]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 99697228128640341658328441189710955878778179499377255028844292760014097493641978597359972267486726791504691278984217348332961018798216396031032115817046961358353639627211674268949349158187994747115243482080376890419443227243853594801728644468018164517663266368362916927867339579351450538512877512343080510600151613068298757961711186870248117657159719991646396331268419728549233962211538635984450417898319195410764061398075801962042397873406600948886029233671940754306175767474251990529375081323357530862759395944624853226343311195828481197401784728127540533047506038535792934549666691843551550135123043680025165729645597944787206406702677805004441414616837990352084925827169944071346081995653372705600621760405315129093542531956437548391379257813707808707631564980589567810797022496145429242443671146410488364192037625926957867438901997778374968801966204565907391224878031513443261094177677396988698351033994271795123819714042209145264308511482931247060651613824714344193662166943536526074428430172718094716275192506290609769296238849559335948854969537740777384562366034556226333030881353043368446234000209600840655912284854488337895587636406109024158079886802815228213364858047953855625215182594802122012688248657432857840785932987193515322971702191022384811465013229860979108997429876552729615984462246319843747615977505085166088577815514619527310305413494519452333411143621359686173545332166042776826295342833986989777599119537810816032621484978164333061516028881259973566568882247263740951935511830870101361141658442630568097790128798718132042287907486204047161981561324454897028403520456647446895512800958093036999509833092078511218136432214362274516519507958631318360132619352530064888254634582592244057150800490946086236572793867146696825276798305773937343043812157111438552326270207487970841671678570983677245547427884797319481117079234975984080356693749698276394351043337451917939899680332849781465907370989052014273065986731464378250040376400372161523584478298199294105067154067677503226117809186641785459168257154333235903752707006684468551503341976466005078440477553265212377416226006840070366284503062623250578845485797049664443359122928184194056008484588874572019267978423853895288704937617786238894995589947441051435570916934558158166698007185046483839004990745926396948914190967540104498751904609852025642284759393390244175994040214597706623698548831298600992011776160574004310060366388610408504474532285825766329168258271358567012145689654205787794189948255048838505252201351147973601221904554458689462020635943365600519710383752451688521001389119874372424414856925112954100730847820384778479098143588088966511314471459383508605809916391505919062039836139838324159445342496271213587775610179857557225993044162987459981673013376805416592128533478141085956563808649536168748236537176513580551995610938009115091865970591883647406015363232662402851200678318057487290150621719602343463824529695823419813729111400956521461932203136904361899410201753638546150043881937666205527229131677217973777813792607830474934761272841298571109017302252641427754123305618299504066290205805073071934378249722614661237589998368113782738345126695849566479315414809493534745675954525956100936152152965767691242921511055112054557288836415142273203302011695457812775806882494532052544425537066761386553733640636731158494457520006165605526829458637508558625170755705788428546537316616062749525089599171297700207140654423598745519590319182882008406455330022039119784484964268)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93546141175434037120836570090936536608644858291685]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 486 s10 9216 (Replay.Compact.unpack 486 9216 58754999424014019860854002518743077261070068955019937989582637548171444859034729652312419068119686458219672042053713398270058012798577444223467186458127745651219847159860909693015091850204932980524044389689527766903148265282029922531966732194779691763420299848744352231485134897567309250809620377349358912273178237628933800094325051537338385683509523816029508887644417021424915056460331208627169598772455139431832772539726827056373654915013383188760917444093046111562611752550728322883544245005709393924019974698620691493034771373177703635748745474904568348631483870221870980887975982012989258815564851611071352800000579440180341739856859894668617716355364690711550148599574812945364269667201917296834952421500155240700735858355702289390540572232804291712498323668441583715906984274177803033136817261828015094443698410379696681211867062282038302829312231753776676710175237071771543922430762456108017898382859618332369472534982050286672437764664386383467812000920146186458260303925409788379179727327967548725036615403737765278753987393910388477028533083081469596239979508518384592085161489441271441045569885040764272010238480787390019211864148713830092390729636923823530626445338853052854816639027860584200463643752440465076668758845086851945255009485609589239556183494807365792805615695108431282077759844425286041951597385902286164785259580985350731291168516801349773212905837309480670288359747407079262661658963352332014787110673108415639327404168375049799772202703115760931781611235495261486713344769687428093768937818490186848820087749366208600215511594876557540543382280949009099205415770895013329178587744463545047425082050870547276095892549567010012513848332284492351147807681132540038163766143685541025055616265962642197761979419964705106323784372266329142539638587477240182226609849625524855081103885408613960303426988478236517040415832458030489960333732328700914727778966548792349953039095635818768528712876585673705564616357246781535424207648280481782554994467552041773679339547871664113505919573895678195276028215268565925752863761237651705734838935180469734442870422607148782213350573838825172784384011610988939277487058208249008086348332778537591667191548896334140300525468341458262447161346928398994426428632956483721193601829703575246431714627040615207427643176377756089321876027195121654290322352450285310668936529337343595104392333100169694505860293444039233643919694145734541960953195945739630793177443196407501793442389783091124800854882842529563276294556447670582967764817292824982191221962377872168495380641795602842657272096500436434716437441132415545674336455908521567292162120963723681185592729307879905388627276501070564984937812377203507819515380112152344281255518)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089291236088770929126980435074109568025597059178057084139351528037154816 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9701
  rw [show get s11 9701 = 115792089291236088770929126980435074109568025597059178057084139351528037154816 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have bit10 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089291236088770929126980435074109568025597059178057084139351528037154816 : Nat).testBit i → i=29 ∨ i=41 ∨ i=112 ∨ i=120 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=225 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089291236088770929126980435074109568025597059178057084139351528037154816 : Nat) < 2^k := lt_of_lt_of_le (show (115792089291236088770929126980435074109568025597059178057084139351528037154816 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089291236088770929126980435074109568025597059178057084139351528037154816 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=112 ∨ i.val=120 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=225 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
