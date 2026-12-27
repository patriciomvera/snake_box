import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719172731011) (.fork (leaf 108311895646339) (leaf 108312969388163)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 41233498071043)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 24740957921293) (leaf 112709673787525))) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 82209907429036952849072140)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850312) (leaf 12645793161219)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 83023128322179))) (.fork (leaf 116008477155459) (.fork (leaf 98416425328771) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29138736029701)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436))) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))))) (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (leaf 100615985488019) (.fork (leaf 118208171532435) (leaf 118209782145171)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507017) (leaf 6789122479188201341064))) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (.fork (leaf 120407194837147) (leaf 120407060603027)))) (.fork (.fork (leaf 1286173) (.fork (leaf 8117288054694580748428) (leaf 1302559))) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 122608365609119)) (.fork (leaf 122606218043535) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)))) (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 88521357631641) (leaf 88521357631633)))) (.fork (.fork (leaf 123705863954589) (.fork (leaf 88521357598865) (leaf 123705863954577))) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 123705863905425)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 1351717)) (.fork (leaf 29140078338083) (.fork (leaf 55528894275619) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 99517145063587))) (.fork (leaf 125905424130211) (.fork (leaf 125906229436579) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229436549) (.fork (leaf 96218610196643) (leaf 100616656707747)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855))) (.fork (leaf 127005338427555) (.fork (leaf 127005875364007) (leaf 92919941079177)))))) (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104984289447)) (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 6789194545579406164104)))) (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 1417261) (leaf 90673421238059478307602444))) (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169870) (leaf 131403519221931)))) (.fork (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 97318524493969)))) (.fork (.fork (leaf 132503030849705) (.fork (leaf 132503030849681) (leaf 132503030800529))) (.fork (leaf 1466419) (.fork (leaf 63225475784739) (leaf 63225475784723))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857885867424645268) (leaf 105015777091763)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642742935) (leaf 7010591510958326464662))) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))) (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614182553) (leaf 1564735)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 140200551833759))))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711))) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57730333745223))) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 74)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (leaf 1679437) (.fork (leaf 51132727140427) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 130306155323595) (leaf 130306960629963)))) (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (leaf 101553901350691461298487368) (.fork (leaf 132505178579145) (leaf 132506252353741)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 8855378520966094717072) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))))) (.fork (.fork (.fork (leaf 133605092909203) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (leaf 123709622509781) (.fork (leaf 136903762043093) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))))) (.fork (.fork (.fork (leaf 8265118743802991411352) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784))) (.fork (leaf 9150593986187708924056) (.fork (leaf 52233044189259) (leaf 122610379350219)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725718605853)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718491165)))) (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 123709890978005) (leaf 123709890977949))) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076))) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701855)))))) (.fork (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 140202833862875) (leaf 123710025195679)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 140202699612375) (.fork (leaf 140202699612319) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800609)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430971973) (leaf 107598678076773038304280612))) (.fork (leaf 107598678076771388835266596) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (leaf 128108608413863) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (leaf 66527500755045) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744)))))) (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 61030211084363) (.fork (leaf 131407546245323) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))) (.fork (leaf 1941613) (.fork (leaf 68726792478821) (leaf 59930565189677)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057823949))) (.fork (leaf 139104396091597) (.fork (leaf 9298226494919463764140) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 132507192107185) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))))) (.fork (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679219))) (.fork (leaf 8255365235) (.fork (leaf 7986896947) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))))) (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260759))) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)))) (.fork (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884)))) (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590881)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3449251) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3457297) (leaf 3178773)))) (.fork (.fork (leaf 3424537) (.fork (leaf 3326235) (leaf 3359007))) (.fork (leaf 3391789) (.fork (leaf 3359023) (leaf 3391797)))))) (.fork (.fork (.fork (.fork (leaf 3424565) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3350935) (leaf 3375425)))) (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (leaf 3522881) (.fork (leaf 3342661) (leaf 3162439))))) (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667))) (.fork (leaf 3211601) (.fork (leaf 3391829) (leaf 3424597)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3178841)) (.fork (leaf 3277145) (.fork (leaf 3178845) (leaf 3211615)))) (.fork (.fork (leaf 3318163) (.fork (leaf 3408225) (leaf 3539297))) (.fork (leaf 3391845) (.fork (leaf 3424613) (leaf 3178857))))) (.fork (.fork (.fork (leaf 3309929) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3482023) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (leaf 3449251) (.fork (leaf 3539321) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 67))))) (.fork (.fork (.fork (leaf 195) (.fork (leaf 10201653272) (leaf 12080701492))) (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 12886007872)))) (.fork (.fork (leaf 16107233392) (.fork (leaf 16644104312) (leaf 16912539772))) (.fork (leaf 10201686040) (.fork (leaf 12080734260) (leaf 12482723851)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12483387450) (leaf 12886040640)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912572540)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 102264245534736) (leaf 102264782405656))) (.fork (leaf 116558433779736) (.fork (leaf 131951596797976) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 102265185058846) (leaf 102266258800686)) (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (leaf 102266661453876) (.fork (leaf 105565196386356) (leaf 131953475846196))) (.fork (leaf 105565599039546) (.fork (leaf 12482895930) (leaf 13893058618)))))) (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 131953878499386) (leaf 136351925076026)))) (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 116561118134336))) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 136354475212896)))) (.fork (.fork (leaf 138553498501216) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.upC 26 1 [27, 24, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [24, 30, 18] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 5 (by decide))⟩⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨(m.pairC 28 0 31 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464439813,43759407110,39464570887,43759538184,43759800329,151735020720139,46182978195468,81369497767949,362875617185806,433244361363471,362876690927632,433247582588945,433251877556242,50583172648979,59379265671188,59379802542101,332092513292310,464033908625431,393665701318680,376077273894937,19596021786,23354118171,27649085468,57720213534,62015180831,62015639584,57718050849,230917039886372,512430675628070,512426378563623,398961164933269543421546537,63089053738,55033827371,63089512492,63086891053,34536232497912903700527,204530908565552,204529834561585,169343313154098,239718501879859,204529832726580,521224621297717,521227842523190,21745864760,25503961146,29798928444,208931102887997,477245766996030,490440443531327,477245765029952,472846644777025,490439904563266,543216462696515,208932176760900,490441517404229,490440978436166,244119770468423,512434432610376,244120844341321,525630184984650,521231599505483,525629646016588,516831405510733,31408623696,33021464657,31945494610,33020285011,33019236436,26576785493,22281818198,66311589975,67385331800,65774129241,65773604954,65772556379,67385397340,66310475869,66309427294,67384741983,67383169120,60941766753,60940718178,56645750883,302267762492004626020765796,274910391472229,266113224183910,266113223659623,266113222611048,274909317206121,274909316681834,274909315633259,257312834621548,257308539654253,556419732115566,547622564827247,547622564302960,547622563254385,556418657849458,556418657325171,556418656276596,538822176313461,538822175264886,538817880297591,279308438048888,266113761120377,266113760596090,279307900129403,560817778692220,547623101763709,547623101239422,547623100190847,560817241297024,560817240772737,560817239724162,543220758712451,543216463745156,279309511921797,274910928015494,274910927491207,279308974002312,560818852565129,556420268658826,556420268134539,560818315169932,560818314645645,3723878398533908715133967536271,2416686261896018120986900336784,27451673835331179581587,309522645737434884140306580,295005647204103767823323287,23909610725211147210907,36780085405,38390698143,40538181793,44833149091,7248122021,37853958311,38390829225,41612054699,45907021997,116561923903662,116561923379375,402469848453296,398071264546993,398071264022706,402469311058099,402469310533812,391704363136410020340699317,391706724319651455163306166,31289353326164871090359,394124871286943072905269432,33945864629959086248121,200133935993018,472847183614139,481643276636348,468448598134973,481643813507262,472846644646079,508035851194560,516831944216769,503637265715394,516832481087683,508035312226500,25962752060549764190503219527389382,2079954478262363281442927644872,111947714761,110876397772,473913975381508598435877072,494455678061052546466844882,117296390357397353511685126152612004619517305622747,2436553755900015486631912181981,113021456606,2416724952245188803111183749343,116243075296,36750364204313750999268,20771653705709708026163038458679525,295010370147117758516138215,278084965896596592349352169,291386101679666085457367275,102823137518,102286266608,113023684849,28042366043830084112627,102284431607,3773395991840173693419877044472,696981374102783336584288512231770890440953,478750269027835068952154363,696981373615926277934134157719443315626237,2535609512110016986025940717825,295004909280271238586568963,2525627403204806843238224007430,162185370026511246986551563982979010823,27747218134252147839241,37783417958417406103819,3783299521305122794240196153612,2466236504464184582819367489808,470287788290532664729211154,470277161668759962972721428,67797605706495997883648211980384342296,309522645683378482124132633,1881890119114936044387171766555,27009186215327559356700,3723877189608053071708579172638,309521760077484981921517856,170161387157184808187556202357419348262,461828407236833154376339753,10304702164991478401066422056653101,111948763438,301056475002715806500065584,309522645611327497235796274,10304702166201142054406405964435766,37783526058004213338424,111950074169,309522645737421677652578619,3723878399419406515654096589116,2535609513438380746302056534333,2357267556681259363553881133374,1881880445346907620353327534399,3179184781543543384335481311554,2079960525695456527984223686979,297430878405763610013012294,2466237713242430244858865783112,3773381483992360453135567819081,2357267557714277038278685790540,2535609513438380695726400180557,2535609513438380695724521132366,2436495720376259463441191571791,2466273982050450724810612576592,308303240906033336071000401,37634654943360616010067,2535609513438380711117683921236,295011697718145550341771605,696981374102783336584288512231770889916759,3763492480381408740881655828824,302266581756288516842918233,37193104116044647141726,2476152119350389026202514788703,301058836456188620449812833,24989077542822864908519858592584034,70456386216624323759461067773664432487,372358007887384040822149481,43204940494870398008804077117526118763,3783298311641415349487571767661,30506011840789780536677421177147759,479948568225676996370370929,301058541254246842370396532,101210689911,479958604479581744309408121,70457359891139638563532955323616924028,110873776509,696975387951878086046353748768250269405566,3060266366442401038075685769599,116242682240,308312981777792938081489282,24502240263406274219370601326875011,696981374102783355927101626065835537731972,1257898213499594034883698889098,227305210955793596409876875,3723877189608053071699988222348,276871759909884336914338190,3723878398533908688737902825872,3763492480676610742045980365201,2416716485631858351272060948883,115169989012,3773381488715303467134850044310,5709671416650001142840271284790201343992959385,30506011840789780536692826153062810,25962752021863695313052498836361627,25962752060549764298616000473764254,696982703330828645146361929322973008728483,213351479155282403686396023352931914155,25962752096817538850997489246409133,111947452846,36749337333016075899313,114094018994,113020539315,110873252276,2535602258997712979467032629685,2416716485041508486718147039670,1822468994867658184605565194679,372366714822651027402133944,5397335743342004957008384139956039195459457465,25962752021863695313052503131984314,163514598081719703039442609691827179965,34831632655246777520575,3050424501049698372594478256577,111949287874,2466271563903663596975080739267,297428516934256594264887749,696981374102783355927101626065837685215687,83086648750900355681845256572353122761,287123632921345234632269049637967237580,680645824944624516937202231289189549871573,2436545287220325404174139560406,489630011036498777707057625,3723878399124258614864468775388,32470161148251430588894,84415795448678549124518348053125009888,454574999821002989960434146,30992789678531565930450872033055203,3763492480381354750475570647524,28337117550869238256102,307094608108371947339878887,35420667275173707649513,36601258895891119215083,23909718829193849737709,32321614270791040504303,256314707179050564649095664,83086648750900355681845256565642007026,2436488466673677744489534001651,37191554706249824997877,34240472037204135481847,3763492480676610709047746138616,32026394321216353145338,301050571432061103376732667,470287197922664710911758845,459410703171527897864081919]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 912061505996669876414090041968047271126343729597505007885046249821822309521596726545383480371040888850555898865450207526143624959136349739134791319819983679110976139563753507697137086742917056649107648481369331122899408073985420250259097864421463122205132766760581298875515736988193893973496743902968795869027250908328585198918434582346561153671462200694415763956755559067319042075296189613345559736148565043148289809203315764582906703747771921413727556789858583792994615734170323792883074610637630496563272821556973758157957314263282219379890103379220033397429079714352852947278243321369732761437889037858555246201673060441350980307567941806661729677783242239575311564610916265801487628805091855294794225352765522726304189893035057566619129385984361334133974082913332472156059528906701532702535015727574818805854507663056951033098091188817962874001908071618807534171268746213252716489938011752600166191917645403570405605664595129228237760728947236739839425725599864703188892450733752695647913409589945652721119729328463861886594461182261725622489019722943563247832135793860525899717149261854522328809602529290065241348181903317948496519960868560737496088795096335435443038004050183331316662378565205622649269874046611054253097014334039606786255540157848120691490983748121136648608577691360259486304824776329159831265924794187400047719258279550537149138984200432309830629680743320624484312422272965937245492992512063318708302655146063446452414477361585474970006180414505211654814371503750309767895766597781493317807943011586779604104514023371539850524068049408205031138839310564752781436078725314722955377176555860943377452774740929140579286873830139240089490467350798439663007536923418181762664223697058484537287117468480320254130356513401930020685074652940083251458228054242727951729131277307501698515098352621437795320025333468347177796643369717925500982777247705359979993942822538602682869346693951002287779352429084615981876106532415293427721293232591148339868425490835468781707806321032026945196518466101933501571462182008607657668968376541489580723435319165145904763436557816401664726826656548356445845088429617561139195236761583212472193009819297564639719474689140355147624556261425365878469886203902223688496416102761183012574686871347617196160465680776414409756088514293832996720425892787306586190828735592045236482776069189082828073473111758779442583725481664597230761319311939409083421783473924677240563053841387328599591914669984539971721062648220636915675339405123573921381828344630527740612641646572723055707999914488762952602747564289183677166058780820854525431844356372575768539423809211442614860466642443555549489244401767226154418546466559230620338994241675048374883311185547533582878119993657693958326667307183161737783956485559609302516964596694779524129172611341833551447276565959442161147578920817458230343451243929417053790590924721266022551924332258811517985691925679003374066644898904509664441282801321787654211095976423483875731989145436729852521628948340220835778815330949491497343840732410791145816696840332568302379890124884529914563361646186316358332550898358087721947589440421138333192683621315674078016994262057139448040183607556110445572702561573387812450735540754112129669221776567066419644909981551970774093161717335189465897144663131510662204111344487313141645037956993908026743043546585303004316804120755582104278437351217575564558097977582920797441053900049019980016688886426201180516979603159466039985444643377192440482579263476614977928206232408457560255118343235072464358047441554408385157502937426356138257559799248158238460036974166895878095873247127408160063813822979735868597407050396962535255245816392792303792925501255013535701426067604357378176804318532412783081785843011303640356044980417789986874515956281585724277188117271965433663347818279537210496061068694690309977065118505828856702110339766455308306767838881135208794829274586805781630421658471998360631198045535435739214435860001954329222295149420080243694289907429219682784578430964181927022516910456352201154820999049396914393517474957049477592014466852062893301587908153834446082969543438436852424252591303826151498152743499687665987081192016758097797968857120795246081456664263275021394523811517300738)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962752021863695313052498836492800,33060384698677232177666,232141208409157646095979011,5709671416650001142840272022768066078206071300,2466254643221887598878313484805,2377097571032919202356698878471,278084522940507657128972809,170161387157173928150219493876086673931,2278072040624558996555669770764,2387030107042360282587636503055,3763492480381408751883483222545,34535655962384952005138,31583672463447323906579,309522645737445879256584724,36750039967126250623509,340930363831955191593767446,423138205676134613663027736,2505817944724565500779637281305,406215605402765844656951834,257528946796054668970463771,279289906697023172663087645,19554540751508868847479372302324265,1257898213499540007081870234154,1257898213499503969488221245995,3723878398533908715125376586284,3783298311641415378067088445997,3723878398533908730530352501294,35049271596843900279592537636475439,493256788495342665231176241,493257378863210619048628786,113023029811,475123491568991181428036149,484794307758040261008233015,109799379512,282920816586834130061038138,282920816586834126302941755,282920816586834134356005436,34536232493510022730303,30255578934535570723393,27451890034504525222469,27451601773342047933000,37783417951811477475914,291385954105665107338072658,2436534410725430145565474787923,2416739461273719756116578144852,37487134910811498943061,26043881732822558899625518589284950,252573927969500865359264574892102455896,256319725251937743998358106,3773396000105323926129932505691,155537688445777277236388497035341140574,302267467019816075650634336,27156778182317086839395,2436525944407211570107343934052,270827721143586542874301032,85080734004727866412452671873484853865,696981374102783355927101626065837685740138,297428516934256593191146092,277154422952952319775224271699651990129,24989077562165678022353925388538484,3921925832277013384419533460089,37783490024808610927229,26043881727984345999176293940335235,3050424501049698372588841570949,2832520458062155433599218324103,26043881727981984815934859117728397,170159034120305716903096051452288176784,308313129279648350223536785,1125473186273193690495435806302118689965776031868654231,9612937585880030404177053209725538007038655396531092525727,309522645611320897482625697,380168002392596665094567311982422365111180523290694312,295011108088942715088802475,2228552016921805903403476980398,291381968834106118040457904,2535609509748491449034037269169,309522645467177120492655283,309522645611320900167078580,158193547971970129710770387913176584887,2436495720228595432264582238904,5397357526731373475494443725714463767805498041,295012731672674566862410426,295010370201160965587342012,2228552016921805888008971621054,224885882604043194320360137,34831632655242214118091,2436495720228595419067758449356,1339506269842891825582891323307040767283925,2357267556533577324573147828950,25962752021863400093072131648688855,2535592586705766480249178591961,309522645467170511610942170,158197361104602996403881832455363662560,25962752060549764262578405214032610,309522645683378491520422627,27156489905753658495718,291386101679666080086037224,2535609509748473419229479867113,696982703574168047623575859793126546117355,259947093583189105867264750,276876482852898333780480751,461828554846816746537980657,229723062631075845329588983,36602375944750834127612,2436487257009826217531498337023,3892234614885201898028365320961,170161387157184804055089144904447496964,3050356800613450082206221505285,3050424501049698372593137062663,4050661917871631396599383659273,3050424501049698372587767829258,18243686561005654557808087485114705637470835471,1065681701128784267321395332142932783121537472054203158,3423140386208715544,3763488853161210035830299431708,2278081712621411723947773072157,3723877189608053051911195857696,2227012519653604516969650643044061765899041,301058836456188616423281442,549939509884731427354822205739844720661285,3050435381382074904257051628326,2466267935355065087440246281000,2515764992124333313368958767914,164839363372904209184767779658851455788,1842250647316016467262979248942,44214974365898902536844484252674918008472383722289,2416735833167915194939288621874,4288379048182855850182652728115,44214974365894249751705042562472903095274088567606,308303093242002159461765944,309521760131583148199023419,3050406367162404153156858975036,1355848464654430051047785915155533694571326,3050387024349290319090063020863,36306507388855183971138,301058097577522590191424323,2436557382677474330519436202820,25962128096456822802563099775243077,2535592584787124941598610723655,20771653705702918777550617446257488,302264220284781517201019729,2466258269556624620181180453715,2436525943521749829172438274900,35049241881443712377145271124759381,2228552016921805903403476587351,282916093842033505268503384,295005647204103770776638297,295010370201167567222084442,74445774203715786664649797383481398110,257528356446190115056554847,3723878398533872664338930373473,2505882025615091113713096004451,696978712887878944851374525505055321363300,19959713518990767974763075358462822,90989450219101622767208941065596021264151551480689,33797822254624552358782,276871759909884328860095359,37634654943364911502208,299849023337181873363260289,213351479155282402505389974711704523654,2525699947904559654834551886727,227305210955804592599896969,3050406367162404153155515978635,83084944741267384262372136243547476881,37193104116061560673173,37488324131611509560221,37783417958408547636129,2525689065948707451321907483555,1842250645987760821963344122788,19960278086147424687370381167498149,295004614078322860752016294,297430878387744801109087143,309522645521233511772427176,3763491271455210764510153839529,259946208121428378947195820,279289021235282238562309037,291384329711228145885451184,302264662988605082016060337,454574999820965605759783858,411053227052551430178739125,155537931874327154052499199695538426806,33832327020622881016240913838642103,10385792185693475230774514389128120,1263270388498007776488519175250531074249657,15091123008167146522075523541242810,84415876746671973370733302711711667131,85080409288071160260177547784528466876,15091925293661563170064883855922112,3179183572322485750752964514753,696982703573979861394791368157268372231112,9317956058758073430759218042018397655946250032988809204687,2416735833167915199338140570576,2535602256193681858647042823121,2535607095586705494857716995026,1881890118967272017599482237907,2228535090779487476296339362772,280504588657422124186735573,232141209256012496925922264,1350389322679107626046644106750268573062112,296213834703536110908838882,1851340786573205404646491160354512563901412,1328615239042711351141044206864313817568231,281711742868965957671130088,144236329477869022768143103281522873322,253901135869125508853240813,2535609513438380704520614155246,309522645611292308568740847,2505885649293406934004113478640,25962752096817538851017276697383921,308312981777786339131888626,291385954105731089848112117,309522645665377289028506614,170161387176995471461114108379293094905,1393962081806558281690086489960476844037119]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 35778744523127395285836989331887110116825088673695551116683464842909879465820176663662096028425957559132390605157200735003337235279527672961276937233867987959549514675809040771243075103021733773028124554778120880430922572933646149155188158811582128157303237218784136410315654641824436283869762065920804544602927270902037723251545135757100605503325238829222838549442065402915194184700163168339777217051583024187533477951438144637625569473515016296151602618780224980458606903983010734534206637019505163386434255203245284945939568567971075908972016034644897285339163954076880244488173023947453068537953651430230381309712243035394548271449206324818924362562583004144212383460982880476338109983303160045803387858722767423781292060472504885418186854406549260229763481676369263964212364277623649630129692073581591686513235138455630489664976987414190955563567416457697336944402207687898678698043599253640948308070634558259596130634493975718334508580612161888277415283454223320342120514876955503261912131055737222369958341487316843633101383814207713641637951976711599644420581880143952781016951591958721651467092913188251148863705502680358469081062692364151190142133160345923485213283439133575548474588848790487897388828832136621262361600924380510278031906551942419618216055273837347974404974094546576959331882683367115052716169712494681877759453528749633652775025313959149992723649520994548695388964821004587533806620404812650963553396650461363133884241217468571747210566565313491262343419772922119003446684566941310139178464726139209043198223981614825519912025109343410551793073895908928291814643799361995147708859497777573033316201858693320821396015494429278529968629525418377101901241939438714856787373341127437836111848301343300745743894591816630030594720344498561466265301562146718557709354984394804279224082559106074657443378126101941499769393974207045997508259538954036166308826371913495523170102092306665596748360540306162625237246491846839498320236409817060361393482643736782059160012384320703327382845737939058235693417908113770473877497739060142183409114659900054538638190270765729075056580222178601043145941425162073928993738620312701879921440683709914282748105888627094036465220146254589963785894665959609507161866194392576766668102669792057992311153880586599690676962696617775897397045739661904141282583743262973872574253087267097249274704064845401937549258759418927185794472034244587933321467606109850453564205651274003599582601053663566099608143514055452742204214485351334672053038188360962831987328422300915844644990821513871852030255504209605056971902376702826766840069771485739749336153600805348375741937933091916187779661009932219940750607756075025633321521764349615493200465069818873280863253605298407904795975214591796833096470249832190987511192452402760992246825031448502529001642197047337264373250432586720917612714631923359422794329614655053046784270210929644614022351279233101180630759549702215148975233154337939776119451659707889451634209500822022921192500084294036761374585818104448760724766922236142929145736091792652837027312085061834537640145405165236312026032649750059244235070399812890011475084812104973647909663366691882608340767108736408457117885807165515687206725333617475451320769668464973608500693452959521051341842014820552658558197404688535660960060659806631400129038312360174046078024236717831211094280203769467683326248719520628894056382847881027819350758708671974354943811712672257320543107920468261538159871395892550489944890934880952137664307558635444378682964696464856205828162969768406861137486311033856369126457879528203164017875415289595715934338023206172212500530624871236591730458745241070768267134337276756050673372571650303286022493141041297427309542246635878147551968844682933388758336392248760403094099862722567381699896415313270405896413609439115362329598560282432456597336679510166727429859958970646393763657723416234)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309521760077484977357624320,25962128096456822802563097896195075,1822452069906255648387078722567,225993748123297664182642430146966754312,304684285785520993186747404,74445774203719413442108641271005516816,3842681952546502449131768648722,302264220266753909519619096,4129921523083683325880294609945,309522350427345129734837275,224883374315408254658483232,3723878398533872686337485444131,309522645737417289002292260,295010370147117773816501287,1012748121562419363268428543039043153302569,4040861164074389980213006898218,3922018920302993473822690972715,3852694278103012178428340016172,4050764677304114359831013495854,3931922433532717853440697570351,32129178998750523526055038532621360,556773302932040751847600891151002197351345659901580338,18243686607529851354858780431838919354449335347,31885790102850254518607882222474292,1012750780342929491594304355894836433392693,33183864288462657484598990573081654,1012750781316604006905566364672278699119676,75530649170071722375776359697004357149160299915431333561832512,8296568741402431440926244781330535959532606530,308303093241988962637878340,8296536068313599910259693291662879780931572814,2436557382677474330519436301401,19960198792695831695346800077247580,301049538324314384410580061,2466271563903627561578576090206,2386991416988733892787251745888,4040782583748739252703300097122,960870833617900411459386097825791824718523878904894570,2535592586410618531096072557675,309522645683327902709421164,22068182769256617980728024725066864,1012802627212815333718648800299013289874549,37635645818847963878521,27452052210247781717114,299841054757941240663938178,31436548934595548845188,30992789678531565876379096182625433,307094610071945784262988964,257527470606111626542814377,287133369458513521128449748148562957492,3783299521305122723869572928694,1393966071437904593545115353086221549900996,696982703574217560394166525173456816280778,4561080914962949933082236639145429298589737837247573726419,3763492480381156550302202991831,37364448460065624478158331584046646419110259925127999301555427,556773669422650701972221001680412709949056171641869551,5068776062986056087161002000307154345221654749637102713065615023871224,37783526016212301485307,2535602251027944918289034843388,301053965632928879660012800,309522645521220304209155329,921959814204051972555771734071733675455733049170531588,170161387038329262099406661615567574278,35126762546024131368199,31731696813386354169096,309522645737428272843035915,287751354254497071139165452,305890112173789270858405133,20771653705709708188312412492731662,308303093242002159461668111,259946060457416992473519376,295004613916182279050859793,18661936446235444919073611968222482,154207811095947004944420293840526447891,152878501970524879996111185098219263252,10304672454427731124352693495108886,85080896432375420563026447766136460567,2227012525333085255161445475050470986945816,257528946796050270118876442,165508440006055502898292060618570372379,680645826567266807663659115866879775741212,1125538956746035802450326715090278360253476283946833181,15091905495089615158857446729782559,10304702135972683325216325318251809,112543922610549833117153233682144512514499828454691,297428516934256595875501348,3763488853160777663870545040677,221259253493999756571612454,10749993767720333281171622076746820281714939176,299849024472097779044848937,20771713132869433826140116972541226,85080734004733911041550745019358287151,224887211526445537835816240,5068976826192423654956304309792344823407038820366679620423999847273778,276871759891869938404857139,556771110813421893792118512395947999283009102318605623,1393962083347763920039442335304664366257470,276871759909884330202273089,2535573241235889101223127455042,295005647204103772118816067,295005056854223827994547525,259947093583189105867461958,222469359995307095705195855,2297839181240535336194228262224,30911660040108546434440618560197969,2297893584083135722607916258645,299841940814399215719191896,232141209364116480169121115,10142205174655927168805367458862524,2416744297419774144175472285117,93544669299027015274510791332182949229952224761283,11329998275099088673640116007527498065869870562,309522350517465499452085732,93544669299027015274510791332182714939417508484603,766317930897629309128792402593242572517829229932221951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 309711742557190057602597401917679016002681174494779781797342550088078262188348614949619184597669912791273751291159535019816522143686671603471888837584430209463016882833661860160635158202221143895752485989698978817278320630174871405993893059036661107662695323151587998573138746163782916428272669596910423478168741423064776560137944262142838708081775761249754120698878102104609004467942379048872077471494238684710327819680808319774237491587242370660479436523142694792760146729556640849982353399773310000242374761333283031772912552273185662758371317400191767105564203320632160391892254607863118708226231256601061514068110480549864048957489007481093962268593633526075807122186974568973937156150791812184508612454787340165263600178248595949786592980621197617653383349610854170289978323504663396055476884449076021204166776244830537875468075518699346924025201426556409026084074756617065358409920709222411832415479066517767311418032338247683923644719362041622775228899662151502377969440336528324943175181977275069434680959924905009140551355864484962179744140050946393484054361995310666754218517603885605132263863566755823535644258637084437608002295772452544493236963850024737008686515518368276147055541722690192635841171083787462156566541369522138366814450315943816308216152950277513056494050663379446841762729974186874044638621943739635152792050243474889538433630330584004054909366491984425746868682380608278412767927898090880794873522544135366989869804064617857634681360215169263683865198753364229792296642528636764920082191625320120508021751213492654943371063854071269347528203834816942646747075311141116253795746768999621147639643138993142977049746989261660862176364893252088604037033377906719264050617001555716435561720240023197523715976933629024518332615718088461331945957949645563622737024947034059473480533417852987426947065490544779265423445828574434156245114150843596892978256949587665287726291538394829703993656607875549208326361384889727121723014935745437971670422429006235559181534746994607523733741376722459278272095599468800606012207005988002180961043584175266048632273956777616267494433486080798608750471090501297362657018759129281716672373590025889143216508692823291359022595342107185023458316345176037786409910015684068047649594123188400804291428356435746871780974949223799016471555568350543308307257715626494410075913165876162486533384269837429497222240967703097820839403353619235672248935556251044797887211960536723440480954310838397952576385314673665489349645011814591891415202582425293235050158318727010231486804917881374593383953223167324255448680090001346153252934348880056712258356783388092640891471685965477873901645030749581155080029837209908929219672889433522229653281824848124618430600973574614433712898488187235122592529316335167124855523928211625541656279558962562224571670874116339347590320844571718502927662911296642722556544906101514475443407827006806359658123915383562485656013979532082564981847857505870256841321184324544188081285018796082633425455151636394303837265042560810143476851036990898958999131473375860687324114720713616822951557421138594549070205836227043587879511899914870671085244348513158045310509017440238880386404857296693140805147053365792656527859036406090923504950695062998411262769841797970899644057202650949575652604716237613708530904408671998539469153196184694222084850875547344951627586870686956207767601514846929244459817224862208506617940352039311344791995789161746100389876301422552709463723733273060336872740986878145109828062565148153320843375416217893108937719821369001212281860128442011554275802304699328711775693038411739320012126700590)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11419027014041383700501805582541835317874038273,2367221851732320216593109095939,309522350535468910897960460,19797929608717460338546900405556752,309522350373271147880814099,84416119897888222538150001747999331864,280497946928776286155478553,276877220794718876200474138,37635879973044040308254,309522645683385077314590240,31731822944967077959202,1017791214227927064858658581561290757905919002899256879,270825063190952745406731832,2535592584787088871020418602566,301050276248127125394167367,2535573241236033231803560793672,83086648750900355681845256570205640266,691536856232048340511687632346929394357835,10304702164988673973479291074090660,33832327020622881016240913838118565,14318407026049481629844376046253218470037198505,2228535090779595582482363750061,2416744297419774144179230381742,304684285785520988619183797,34535655960183508997814,494478110022474897440249530,479971000187099347343775419,282916093842033504995940033,49419254876226011306268572948453685455852956287587129287415492,304684285785520993182586565,152878501970524884423383805984040097480,123627291167492570320668763650434275019,479971000979847245467555533,484806704258305762166380239,493269185067674557594015440,478762075232299007497541329,3922018920745913516358771316435,3892308362164337709785631594196,15091162627084697228513195717695189,15091162641593873603720533023463126,1125494378359194433328157062783902245002389020372375256,123628508171475402130541597890008553182,67965401932045071319971034514090819361024358225632,1677035132207718985038298546093471667361506,16771837424427804387365679667420944575404742373,8296536070308415499187944383780809534018754279,123627291226918528204793380541644084968,9220415133663525293661776795051391201290871694443175024363,67965491205812573697534512931294530995254523893486,67965535818194665686409142396765006610418067543792,117293802969997526601546309756686080473515557000946,18599834260979230348317324145848070723873838836,8296574196556641309587612666975940484497643254,1137536423686868851617105945666471432650350565379675896,2525685431496448285460685854458,231605383173950818781770960945899705956039362351568352229510949912597568657147,1012763409550471420416395488981861707945725,123626804300519518043879131563403646718,25962752060549764190501019967264511,301057655846588688633403137,11419331909700600852922810958149282275184678664,3050356800613450082207563683594,25962752021863400093065534578923275,309522350427393520863942412,2535592586705766480248910157581,37488323995253543343886,170161387127407751749277261536117462815,3783299521305050683868794787616,297431321127621364546639650,24339961177118580614623372737943331,309521760167592153471817509,33945864616761186129706,2387027691404330372971764717355,33797732176031713466156,276876482852898336198137645,280504588657459513487660847,170161387127412587895421671019688826672,1238086333625758402057611089713,8296557859014614950440886608242297733728999221,3451189148037892859902545227794344147200245713629501051930903118845750,1393962083591578686656628887204007910381367,164842852383184686497463024529152022328,308311653486127635640915776,1383056430065806722856459455547539241899848,170161873984532893266576529435173656393,231605383173950818781770960945899705956039362351568353437698863724485420029772,2387030107042360282592199907150,1312271049334613003243416990611792205780815,67965401872147396128329441780553856649998485067620,46773628239752292383868226116718351374027879913319,9342649590422416497156213436849302704317827858105977771906,671442598231360231041407478075843124086313486788051024257169659780,282921849910806416554006406,18580866236196278456958032342226823,36454369578419421517705,14318091169567123229879875365145215125485819799,3783299521305122719464814516121,526612885068591303892818876504850443883434269164394608132781250461,309522645683327904588470174,170161387176930189171688992230809016225,36602375933722696128420,224886916252417603112081318,34535655960184314304423,33945864616761186129834,2525689066096335495486969780140,309520579377813059704035246,309520579377813059704199088,224886916378535984059193265,36454369578419421517747,19554085133958805962321487311214522,282920816586834129792604092,305893801954967176964020159,2535592586705766442863904200640,170161711735163219262152984104447842241,20527878483044863646729603318093768,20771693323411248822722045943814093,15543137329411257608193346152065732241083293368897532308436107031883316160893447215070,3451281308145521565933235518169706059987999463626594528979204064155641,3451279651592063597206248358831371949184492019663725056212489800751099,36454117370227918182396,231607702214646525357564536555848660385728394804532831536734466548733880080383]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1394307533330421433774189576949144429605158295883249548808846516356344474801379808992403902910169312041084811566198887880620466667682949897207866773174204453802026932018955469038806524898035691654412431025227759201698393642844542935573554446407425811955187427151012978783589989253839881560350351243924470686590382743318750634828278117432387144689726290634588889849442740562355572750325099880173377139285003563609121708219540729580517483882632653991528662829490050457924014520332799219516422546501023738048872737815861668515061333599166792111405053055764353230047516537116446038307030358847287178716479761877355326571504219550747884719314497994867366814451886769018889122002503861619587393717501014569709179067503105049445164145587565508932371348900182601718016329719104446715404809380751729367554689114121508134918340207097241824890087684172510412741799733871529338752065987413676295945482748238802522432054192193873452367307576343661773728481459724597105202302809758060550110529465527292162434659519147613639889270685774416731388132580984673022971009466358039121961389217138160624870558697468325634501332938857483299327940380190553320054318570282210385335800926079995568691964006455277706563658918200934661209637798915645374023398274036799097193662662480319173354248173554718390465993578202445167385746386066734683348178218166562704913653303541325699272597267306219571981076532462075810784741474874814625589394625600308309468844050162973552705771005151298181496429344899886930845412529455766586881846888070623682839181561912678056276140826110982459431287010228592912812681592787449983902486371868939529675006477542175131477153051286973741989259559265193384287859137168004887901925320114934268623404270928927553978827917042813055733671147739212730171992062201677977830773280708120142890557805495928992024519672011771631563131541064998025327022617206463719654963559262582044114908982215022237171430971648723511437044207920011486476498886066695944976914280596631990347081983209220309735752814860006038523448780656126388722143277546649924478538189585009801711552141059637516254450219233067804905617943133718130275690092706900366342939721050961699934393412688500208797245218352095947747320426894779926970286993116813927239605800382598600134569391159973706391208631896991112118300623627761430626387382512841056544557975870425647034580833043975501464291409365530628221432154614357136869100098363381734474223011073444024296824409780186478873067595909681214452377537588623635869700772503433467149080520223181762660354456611618172553333029328816066917912862803625340812491302089403082689759369542884348956834107794525515081035949630467461944600161642719474061515643619135776556552914945104200733999025405557440618455876012579892148671926660559882579385261452328533520895455920199804610934593290304421876655639977786472888014084837600393416794550043432002404816665429367358505082593383595489819992271570503169003693754967597270349673466926958664518902270143751780103198863042263286383487535912524573165532141076734658769375860537669183535943721782084760753667913224176223955019982893115477812396727714198466897861710312541211041656079135011045785789382471216549405756025082134332896377298568284818708353723671748497205350534058957853175614243622128846166154416447939145800761083334318723099818518955919508935917113864742874533270082048464255066712347754709996685444249064332586894706313799713961560769340745424488980245141484)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [231605383173950818781770960945899705945147667910717823024195188209631164668022,6277841114919399109942329885291423030374520858943178578040,272037974930653506043418745,34536232493510022731898,305892768648998296548612230,10750222466051739980066223241449927624544295051,28272141500726418308321650506091272699711836224556679046883866704487028878,5709682305021128614982271691762444252172261522,19797493859870474862281299786012823,2971186667128732985179490130073,2505873561068372577633028610203,20203558051784798136689548140026016,64482950115791895160666334893808042065158769120012558884903086,1125494378359194433327183467499174301114930527538518192,10259355593951867486768221362027073932688693435,37635807906653909358784,282921849910747035141478604,278086146560290305817254096,2525680601992122576216577087697,3050424504739119251528302041306,14318091182861350705142466237499585314725599451,27452052210267646138589,14318091182861026186544077260263120301235935458,35450739635292867769319079337669546387998101202565005735446098521584474351,14318407021396939443587215975084964574723217648,169494825760701815080997440309769869554,20771653691202302502401962594343155,67965401981047726323128128144770186175603816012021,2139948091609440739123470255706708730878201,162184477570773288781391493674276034813,3763492480380598022575957645568,170161386582710506505551354389132548353,281713513756401421365614850,75533640774971599205758955238527001024419241940528072976275717,153541249986722924007852920435587750150,18599834260979230308658512338206220072048695571,3451287879114850203236459356739183231774802142997465840375716306655558,1393966069733934586740669001084259381614943,25962742190879372964783418978605408,473915451301185078440499553,224885881487146087342905698,682509580917290314431079423988122852628452603989891436,90622558075951221902411828554312802548445548648819,3763492480381408793662777596278,1383056429903547442393088152048206347016571,1241498965264437041596309983016813734566272,2060180081139954184440602859906,257528651594060106007648645,36454117244881982003591,85080896432375421300968255113074317707,20771653638003073131394544841857424,28272977265655520015552867890099403578420882867326581753951549833767983507,89892610285578024152514922124819787290639052118428,1393966071437746090070946355379199031450025,8296879126780654873584477534695917775430162862,1125494378359172649273850008038646942151954096639449519,8296574195227413482162541398978048067833207216,308311652621324353240766900,18580549283651227062891873958697397,2387028893541549979299991525814,2535609512109836820040680774072,1312278360088589811816613712593753267313086,272039156062743549515209151,252695752310735392380623296,20771544752475598761963195398429121,20771544757314843815283864331164098,20771524945434970195878797012441539,20771544757314844211622621772323268,301056917166045846866565573,308311357527462354112813510,308311358410192070333241799,286550103253231995425987016,308311358338134476295313865,281713809678963120021510602,288967363822007569906211275,224886326190820803376650700,288967954117817928611862989,281713514026654782403189198,252695162014925033674971599,272039155990685955477281232,766338758946249089618316758682581934106312585906657745,288968249265727506011199954,224886326082681635761625555,18824344278290913642267151318194644,252692947072462932190697941,2525681811507571393672951699926,170159439827960019137839232812580674007,20771653705702919029787375045515736,20771713111114525105757118049098201,18256010902396004969420202314635738,19148862845247819802980763767216603,20771713137705137104585426915367388,19148862808976060141312836447836637,170161386622328215720553843805745125854,20771693325828805260029317691021791,2287990064064126699560773687776,170159439808130008918718502450570795489,20771713134078359645741539391248866,49419181304460119751944410932080255220971338924349734971152867,20771693272636364398907620606155236,170161386582710506505551354389132548581,19960188945995473601993537226611174,20690345782161990500268675421772263,20771713129249887617084895658842600,15091925308175758428873304135506409,169495718355110817908169312556040395242,305893211316812857969809899,20771515041914655912825602703170028,2307778970805146310165848201709,8296879126780411484669234009672628194688965102,123633052124577021975041721492536367599,170161874024082901455233089679614876144,20771693319784471363878158419696113,170160494612300656796809917192545835506,170159439827960019137803204015561710067,162184964348595311136352829652300798452,286549217611358073763207669,281711300147112576219421174,10883776458845948558705182557170368461099833847,20771713137711778058576941176134136,1393953442473603002983023349422197451856377,170161711735163216163099975303332436474,1339503607898256465980607828028673109072379,170161873865676142385344647483755403772,170161873984466401903343508292162623997,18824344281917986249016218195139070,1393946130421413299056401496449946241276415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2044160835684181278836651092009814216144781394433469543464436643485507445855620178932185712291864873644049809499923323026701006854552964373159226939304917039245464550904992456186782596393182193434159094234389153464708199968146557277264631996138797688076879044252489989919061859660384824725789814086697296190699071433559623491126940884037151437261091178225465695414968553600388971513070031872983449176925029180420178104778788267812300767156030545365555336548796295156670859128816858944060091458256111195023848921446995779719050749546079610482861693002419691362469933509931365375457081925296901040521652936922731084529363341470021391942602483241282729135214365384982822518515195017592135604308890793085180074497747128174619584055091355903737671169768006549805511809373282206691999630109426962141815863084140356352047483322939634432083606765244024792887482815721350437845495590943973317799257998097958367290334378724798199083337476846227136224210783675459437069465941937362671575948668418078673754020545908674983548989395811420225021667807284966073606276388238162068546818475656396268213587406423847878792280607122804677941581692231914372943127457678582298097663426526981796176868557774894468892467550402109516325848402665212992939401521967174555825226419099813014777806843037948260160775912420167810604209214814484328091163964166612501797678726155165025525154723540803832751325658217358667668175716439405453935799744899230066022443358007012667966075282347480122971730750147489931078681217435596814807631584979085492467538319278287158133103355537615186809646933869519710499096334309954887525975587369871124042335047344503735683245266843813392290819866531067633523701831267271604847896163091885644372118558986632237359416205307969214827996047453358783702966945208646248858544567382533320936995457227634414584622869055958498467995485500010713294807322990571334552023500891664957409919148074292829837316906368208755925679592139069688787769960533877567579662989715943840942164717121425699379520359464965684448622042907851383988851582484375260676209218909313189020069287527181038150732267633164200861701524179449691208274594533444452845590522148504147165918767326255519654743449650235567925622330675394284220324888683169584710731681944324069731713535424297517104332810936546949471489192182547109107955562460596468842489616503148658800786215793787444227951370316831808262422174558503746947233970783238821082394472089671274915539629322759475236232329631486718591913972749167414254345022634988222604687462893664832414077885868855298789599978678640919879856670369839146814885121626388564852299013444038852974051375226347079956891713187215970904221724964663273965074865564189702596233915458907367743662919458795256952694373730816330160028510444790710989529747702073104784516305492329888077295573180966374925516679964834540652201117435748555515945369843701755309656842600325163666695644051140697441181146397841131815259482436682899325950224205816477195463454566549105972544341236743423438276542887863685621822338823242421488690803597517119389900892601567410301589205466175749312449217813213640931319018700357637818407733166773340848615115705262650702678138581740371403234317832383976747296109681843343862268761185781454252207931868016660941049422331347579131896944518929807316540995601206414076701839975686309030310724430491547336204562145222608699435642832044866424026296555132358048965179888035143106904427133278038183277734378965432131526333818542650200921476413)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20689900071762413954201218023496192,154205539436351162574620808029862173185,170161873746816973651933073543383554562,1225140153967384181483326151516534389676547,11419370057219071041445026778682922116327479816,20771544752475156040105426369190411,308308849310788272138164777,33797822252425529301822,162184396351992309980552045510449240899,6277865060162225139455741734463722253955424825347878951750,7847047706192855246726564870192091232507022599640919219022,421300392532778584821116471418110638473583676366176314660194884434,8296879126780654893399981381977153911035599808,51428246235517386320684227621812701095257146713463743567010755,1328605932580491745503759848017379714735052,1339513577108224860103209650414170291379154,51428221640746694941967433731977061974422474772350261974703059,3451289531851535978928909889714256694700717770996144396735850644511718,1897366485546175661678977674912477528616893629361871666593772108751532370659908607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11928364507483402318277148873023634965876673922581505461664768933051198425229605488227670215360219543849606248742532388155066808027913641239797332487810084593153738908724630343690821389579724777183942212265955693193996129437715853577445692577175863482244105812123963990862846574549275868413877798307865095028065888698006943628459771987646195119436876562189919169595159318576613601138319650231570507784528978569044458828186056556707226248007228405723538137167613178666572097693806655255884161331953702875298308578925473337325862803847577272520728040004755300284460176921538451756345946750629920692495691056613990248534625236416859369992937829183889162814163124304039218315186642812966660169918673862273952822235034662295207610528304633370942137071121314837409789036033028663827805385323982521316143709488716364743153910938855807834354169336292594262817330203205043519661206781096347313253457976390793318275638057137683933323144208336456131658123245714706143898138453150455734611898617977467058145020078906076732843632436848215622575777637551894354317089225342369609623925006558037395123443958485506023119140107653576936931386132702558720608965234413128946597208436576399577205109191787381008777943480187378781553235991007807436651319772436680916497478982421409454736656579960349069335263538365703612567990773959132773508958075731818866281384499082740217603609432462046331147146400781646090182670010577551675659188537337810270734196852843601676750315875207676208158511740437613213784432500389001362350831380743197049363011702599132266432128698393107779462597940916628463485079356268309266986118626314592120315647794391510186656489868022287506559363627745749780722073125759640777825054483107781755847358820026594274584465710181866655537734028265918867889314482565709568324388764674139708828793644059680733295534662765145670023411342627564824337820911449337958418124200258972800695107133614532763183099683613115309710594450956227108409891960810289652104426115797254529950078791619765957934663294983107173562750380213442926589126088640728580135836943314840499344362001595594907413905506055742420695164593439552127178274300941559435655729595903766796300220838973967771160101782440318058646065173692503286078059083013343136056896420096625526725726748564904240478891653712458431417634275562634279821473157941925509671543799278437959857819224455841642858570722278521374712371026698279054855416724655601314388319418064341674549047909144623929354449411783870666801170318631495557217966564182264636378315417260957878596263136725188607990806646553531816234444895800487717538196482639248180849236071190803097826956763619919253484648204784163178057934927790474813354737258990612735948809687608054339687551530527044171279577183999177048727279172377418621258412513967183346529634531756844942790861194657697955239016921591292079687206881968644454009509317499542835897806533850341763979586045566)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6277859073851518632077388772150785998833751800222143749150,51427633054703948132656359216363518175783192679595329983880280,421287737797594343250357687832181500547973442388725694917673720921,51427633054703948132656367192542789269424496919395581717388403,51427633054703948132656365863314793484508624015588521437043898,51427633054703948132656359216200813222405949285085350668279217,526612886613469530647593803008726750997239568651416451513138290144,526612885975864584142139680945536434453126262784917571539167354366,1225150123420880146179514967406490798595583]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 646752929315065453280446342805028637671552676958357327167843866538895082866457623176219913208434690053027347528260444835508525233973141976331772771391920766879675178798638330328801000558898422610986032683319858233579128277793261785132617454306756579655767889713583852938700112810509620860782922766408617607730753248146043452427950215873344247801999700980679321015645313304557830446120815796353101681446095241820512582300842552254868410899618276961795290415358987020013805667235421169017015218686282528686241615547463132833674211187484344808572010376582219673048478459479797782829697375847666378636919769306846681693483779926382068729424580686304843140437750941526976199770785310495085945700439476487177690231861107695659191080386814107458621894788747076805967045137299529089651843098833432366366344605060531042538209938285144216429476337864970117072674289959734574842431465208460477590517433955267132273677240258281309893395634827419992255888886389758703970097022098091231963544783665727615771262008355232411956138875811502045451688040992767384547425054877194384594925148067640208843667680399113775991609511626723142385643812521924273333860703172428728155051444065721439616745361542500530576079007111336674590552487101989318895527590834926991650547340195056629426023436804548118447477090561670168110755210705251755283561174699637886547748455150707428117155763770225943845493188705334868109357399920731254854776335767589938152545343334397820383137348160112920829296019342014347471354369252950878136821081149112373929778291576471272223734290807120837611670875368197535663895337683630140613049035857097765631892894004699101176029358480217104753571413224524775118636669356376730921523211612459932498832552807506366224756269467414903232940360403363913433985413947977612398081242448285309881645144910808952924934406594829706113092717558343923230187506573883329569320023299684984067453054797738770898897985274559743054241329202405357541224034360694502242958484732401199893168640747109314817427269292804538846496474739296712678507112665134278312236456696641812467083537298767255757675067578311041536858604363438738309362554006491816776347662055728968804729773772662683917225529812995534999784179213041188006857483652173411880758264174942668827280390583713796210208845100246732117265453049555746287242888645414775811606139193166790576832585313894419775708278090840239395628251823043445015002976134829634551094622290355034692256369893426656008977825393649246759304585419890426773251570296561807305954163239340573879988542484033679520324243276406319143857376609506507353267807705567211714398964504912443537119186131718578129313038612431143992978611693233502691313830832875783171520990918381774818908282289777117239676851326152240439339171903140281622034676094688404850082429)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [170161873746816973652005148738197462649,6277787238123040543537153224633888328090769671825791393464,28272141500726418308357572024084323172171035587478637029949250162178105084,421300393489091722378145653984071564357715745984793889345627234083,28272990783476261927331475578314242603484087710247920647577724611598753633,1897362869030645097721125036146209521263294597458272794672254706508813806672813951,1393966071437746133592718547308433052082061,170161387018469028439629628348236111758,421300392728949987404247894070364097458156290567178735327967977406,224885881487135089811169215,26043852017423403816646216108613574,1393924196049973596252661687972012180152264,1897368295239160454343965049366482365790532073643899537099363177994588826885169131,1043070352079287442795130378620631539189950925247760193873155157237731871245132732109146791935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 44530156446117526464677165357717302495391939469517162037620298505414071332459634593213671283161744089839893292870009931470273758827028488500354769982385593351659212841495075612433765964228213630386514699439091233388388035344651166380130726657504836846667757838663649340335136687648946687921485825613300722446061463932056593355229516082587867253168088075138058858549242214459447394882916393477946137842052423354843770134974577773648393812731035846475912573524159762378293761654211162818734840083181297583541937970304116593748785674218263310161775640217380507522956395366657659680917038643868800253316552189174465380390542741146273893208945361023176833687843322626306523967539644143964279902734406082315766703690648330000111052405218822819051704232172209212594764282584515613330608696096886606212208958433313129617626703402375513130637031882397553337094804747192150220034845162769985775752452581645878109759131254720257565702814998791470624242495712002887202241635113964507311155576126378548991117818906120050940514566437007216499325567884538137690260026428993051886218826402634983649581513074495566720922969550146105017949753794225239075175397873272940962029363896440761541964300417683375850137283910011418076581730603354206455680432570501338297868464247071881937876268739570573181982987278019648594547462973553433335908421794904472523789202094422127661217470100369085200339534513103032241757698528862943658354165365447256786700001496248475026189526700777504062570473404607084143303933721895640042975945897640923680465403559425587702579401344043826551271331912970597624541296674748366678354709772233383709243681662872311401793123669537796363473658509558966230398034238473389922105477840425565311935964738035591731864082052783447422212593864414468772388817535434750102297654432555964566022735412448556217501416968871836787340993796129058688086988651359189949402807902729535148656597344593312280691709885228884703336880687125205517477062923772770453381723986965488213559906614090346332391173050016698687606065940168349715589940001644492828238529873239644480689517761944795563015152318315470449041652978055952226760549113277003224025123209910027184964819294166220474602855348193681758497667145064346573389303499658181260484555541901988795192530755800052723146940826115383262778983910696434046722735086327453416263390612479946508148701605341247859116109218920106044505502778584745902771659190880309180174626534513442151231608508846891748276108907826297679245636034610032935421033680947569831463419539162625076248500547508884940652683005385469285509337442385499479990461858003701683833702064398848451680429892166653645313479248559001212086094512360460293475110109849829923970790735977470165808250376067857635478682573668700137761088173455719749074007011354024150110904752358311398908400138233)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6277865060162225139455741734443860804729000310921839780296,421287737797594343249822404589276213165178182378685559889512604114,149553241451096701841226336848601489875,3451189148037892859902545138433472334826348511931819711868544543367679]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9503292031915076534397234606914197775776488284307633716232584229425765018997289296300469254407523652279340639472861429120698835975468232856418522904715962449422436906059294739620866817583797836457988241345770738013146563944702254290672290759321227523501932501932586624848999731591241502305980323634111865301280612147268283898581873811330582777037041722632365081499459615415929882244769866557346973936845555920683301921133918190941145640049043513838527744222326253456127076136591680394995519376607486145822785794409526818771595345058272666847345670750829395462315415051172552745060854284471484898054526139895503139216096167393286465747005262236621674978809934155279321731054014424916902471790847475225473737798823135519136248856435610830916452450854861458055650155797842952320918932402160202130362511789390565171440876661137489508382500529416875636210842720302336293724335042153587493128979952390418871685143299622846933006083967123025229411893094431325487362219808340992158818748128912730571948236441199195297921488293448829230926604367798481800224056033333147984447018241157970130415720275954465642736816371683220940980124151621237415023122890606599729586621539353731367809198563664185416274907638044169477028660827286597995709421508340085120454814753665212927627866922476377515190790124720824171660876872557898602009451764649783630676233362270647832073304095155370719572889893297064083141201915970017539025935938013011033035561318632078375298012782569063764660921895162514635516403803843396713399383200770895802579039426100036545483557439546640190700716608437625138838898599768020776674152182915095993407221903567993351711586179964433749477468457493570670143764456420715493592128055546524149465747068061314005817026944922046178640182384940506063638594004584845210846253126319374548908232832091540036287350635296352474056219156126824959362610912476139566302549329486108991420889579118920398403888346121795616425042257546061310651133554896281822434465571443450701959084734344813228543026754856977876701254608378319664285326461777174465133125642473085761004265156666377345082287580791972775409940127206069236888607162937829467020515116930875185986998855851180962883296728496737783506880170002131088227254856110111587897125853694934389069129167258926379024443560797047943965335380346945876320483645406374815945940222958923876290701614566938300295206049364602056614008933969962067534401837339737372966918411048265367889656178495166164008075670250463648554097586422663179288878053478407927746425299426567881948875277351666698961759036355861616768218421821197545911765016781011512847430480242566299266088309154632409494573685402082461035341108790209376475232799764758773263249807918082221526633387687902933711961310486183404230689909366910957711294381)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93544669299027015274510788907689311079504574423683]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 132 s9 8704 (Replay.Compact.unpack 132 8704 1108618568080238491848362063572164418410153055646521298729240556619349155344829007505777763037811748468864182007399520586928924821218164407564792981278168264248676646278093500346151244652866460068750508909109578465310148213019297984481883449257426651159034878342150166940434515434681970932044373356607767260186925734786004676405236055738761508613497089075988097888413985065056230424794815003454289375384413234814652513786281092521851705437530298817426175878360329477857978355400491161021316610341015828841307390337855906731286698311349961402273098597773998248260302510570151643243713434248371925034799561174000590371262061209795731497754264901663775812170117819275892102094823901806434946487980197004607389529797340419458508)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350746029950126180735974091112485357442397044408810733568 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8835
  rw [show get s10 8835 = 115792089237316195430350746029950126180735974091112485357442397044408810733568 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430350746029950126180735974091112485357442397044408810733568 : Nat).testBit i → i=40 ∨ i=45 ∨ i=58 ∨ i=60 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350746029950126180735974091112485357442397044408810733568 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350746029950126180735974091112485357442397044408810733568 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350746029950126180735974091112485357442397044408810733568 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=58 ∨ i.val=60 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
