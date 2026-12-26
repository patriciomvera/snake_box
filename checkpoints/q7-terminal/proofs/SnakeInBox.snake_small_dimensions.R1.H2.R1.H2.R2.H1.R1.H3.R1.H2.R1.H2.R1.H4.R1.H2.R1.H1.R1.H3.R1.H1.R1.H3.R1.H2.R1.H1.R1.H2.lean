import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 13745036271621) (leaf 40133852274697)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (.fork (leaf 110512261243017) (leaf 7379382255801213173892)) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 95118293049477) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (.fork (leaf 1171471) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 114908697059465)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 45631141994499)) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 116008477155459) (.fork (leaf 98416425328771) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))) (.fork (.fork (leaf 46730922074131) (leaf 46732801122323)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 84023517546404981246148614)))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 48930482233365) (leaf 48929945329673))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507017)) (.fork (leaf 119309428007063) (leaf 119307817394313))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 85232590831888008332066826) (.fork (leaf 87421711769747) (leaf 120407194837147)))))) (.fork (.fork (.fork (.fork (leaf 120407060603027) (leaf 120407194820755)) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 18143888236565) (leaf 51129237069845)) (.fork (leaf 88521223348365) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))))) (.fork (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 52229017165851) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 105014166282395) (leaf 88521357582479))) (.fork (.fork (leaf 105014166282391) (leaf 122606352326807)) (.fork (leaf 122606352326799) (.fork (leaf 122608365609119) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 122608365592731) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 18144022437905) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (.fork (leaf 35736342700049) (leaf 53330676293657))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 88521357631641)) (.fork (leaf 88521357631633) (leaf 123705863954589))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 88521223381137) (leaf 123705863938201)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 1335331) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528894275619) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 99517145063587) (.fork (leaf 99517413499043) (leaf 125905692565667)))))) (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412526040113556504708) (leaf 1368103))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005338427555))) (.fork (.fork (leaf 127005875364007) (leaf 101716168335525)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716168335497))))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104447385737) (leaf 128105521160329))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))))) (.fork (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 96218878664867) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 129204227498147) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 130303739125925))) (.fork (.fork (leaf 130303739125901) (leaf 130303739076749)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026184060971) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 131403384971407))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))))) (.fork (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 35737416622097)) (.fork (leaf 91882494582086001678942224) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 105015642742935)))))) (.fork (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 66524279136309) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614182553))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 35738222026805)) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 68723839311925) (.fork (leaf 68723570810909) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638576082975) (.fork (leaf 69823216705583) (leaf 69823216705567))))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 9371810785588751483038)) (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 5839118407) (leaf 6912925767)))))) (.fork (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 48933703852103)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 5302231115) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))))) (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921869) (.fork (leaf 51132458688581) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 1712209) (leaf 101553901350691461298487368)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (.fork (leaf 8855378520966094717072) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (.fork (leaf 51132995624981) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 134704738771141)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48934106587207) (leaf 52232775721031)) (.fork (leaf 52232641470535) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 9150562459341049888920) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398278219) (leaf 51133398212635)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725718556749)) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (.fork (leaf 139103053766869) (leaf 121510733455517)))))) (.fork (.fork (.fork (.fork (leaf 139103053766813) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 140202833862875)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551)))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 123710025113761)))))) (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 123709890896033)) (.fork (leaf 123709622460577) (leaf 9445746397716005191888))) (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 57731139264549) (leaf 59930162520101)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930430971973) (leaf 59930430971941)) (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 135805726941383) (leaf 131407143297191)))))) (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66527500738633))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 68726792478821) (leaf 68726792429645)))))) (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 140203907735787))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)))))) (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (leaf 132507192107241)) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (.fork (leaf 132507057856721) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))) (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896979)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735)))))) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068411)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)))))) (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578824415)) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841345)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3457285)))))) (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3178765)) (.fork (leaf 3244301) (.fork (leaf 3326221) (leaf 3326223))))) (.fork (.fork (.fork (leaf 3457297) (leaf 3358995)) (.fork (leaf 3178773) (leaf 3195157))) (.fork (.fork (leaf 3277077) (leaf 3211543)) (.fork (leaf 3277079) (.fork (leaf 3408153) (leaf 3424537)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3326235) (leaf 3359007)) (.fork (leaf 3473695) (leaf 3178785)))) (.fork (.fork (.fork (leaf 3178789) (leaf 3211559)) (.fork (leaf 3309863) (leaf 3326247))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3457327)))))) (.fork (.fork (.fork (.fork (leaf 3522863) (leaf 3211569)) (.fork (leaf 3309873) (leaf 3326257))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3244369)))))) (.fork (.fork (.fork (.fork (leaf 3277139) (leaf 3391829)) (.fork (leaf 3490133) (leaf 3178841))) (.fork (.fork (leaf 3211609) (leaf 3227993)) (.fork (leaf 3178845) (.fork (leaf 3195229) (leaf 3277149))))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3293535))) (.fork (.fork (leaf 3318163) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3178857) (leaf 3228009)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309929) (leaf 3178861)) (.fork (leaf 3244397) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3359091)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))))) (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1138695)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 9663807495) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063))))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 12482723847)) (.fork (leaf 12483354682) (.fork (leaf 12885426183) (leaf 12886007872)))))) (.fork (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (leaf 1695879))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871))))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (.fork (leaf 9663807499) (leaf 9664815120)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1695755) (.fork (leaf 1695883) (leaf 14227767307)))))) (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 102264245534736) (leaf 105562780467216)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664323600) (leaf 13892714512)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 102264782405656)) (.fork (leaf 105563317338136) (leaf 10201194520))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 105563719991326) (.fork (leaf 10603847710) (leaf 13892829214))))) (.fork (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 102266124582956)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105564659515436) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 102266258800686)) (.fork (leaf 105564793733166) (leaf 11677589550))) (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 105565196386356))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (.fork (leaf 125356405981236) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 105565599039546))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (.fork (leaf 125356808634426) (leaf 131953878499386)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 138550948364346)) (.fork (leaf 139650460008506) (leaf 12885549120))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 125357211287616) (.fork (leaf 131954281152576) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 139650862661696)) (.fork (leaf 14227767375) (leaf 15301640271))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 5] (by decide)),⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 6, 46] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 30] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩,⟨(m.upC 26 1 [24, 30, 18] (by decide)),⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 14] (by decide)),⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [38, 42] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 38] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 39 (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [43, 40, 34] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [40, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 53] (by decide)),⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 1 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 3 (by decide)),(m.bitC 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 23 1 (by decide))⟩,⟨(m.bitC 23 4 (by decide)),(m.bitC 23 5 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 45 1 (by decide)),(m.bitC 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 53 0 (by decide))⟩,⟨(m.bitC 53 2 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 49 0 (by decide)),⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81369497767950,151742536912911,327691245096976,362875617185809,433244361363474,327692318838803,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,182524567982107,59379802542108,332092513292317,340888606314526,464033908625439,393665701318688,464034445496353,464035519238178,94567933251619,94568470122532,367281180872741,376077273894950,376077810765863,19596021800,23356477481,27651706922,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,195734815412280,178140479787065,230921334984762,195732665831483,230917037920316,459649822396477,477242008440894,512426380529727,442056560644160,477244156055617,459649820430402,512430675628099,477242006474820,512426378563653,21208928326,28725579847,398961164933269543421546569,58794086474,63089053771,55033827404,63089512525,63086891086,34536232497912903700560,178141553659985,204529834561618,239718501879891,459650896138324,486040249208917,521224621297750,459650894303319,486039175204952,521223547293785,521227842523226,521223545458779,21745864797,25503961183,29798928481,21206896739,56109797477,59867893863,64162861161,55570829419,408630210234900743977504876,195736426352749,208931102888046,208930565886063,477245766996080,490440443531377,477245765030002,472846644777075,490439904563316,543216462696565,208932176760950,204533593116791,204533591281784,208931637792889,490441517404282,486042933760123,486042931925116,490440978436221,552013629591678,34536448719079703908479,244119770468480,230925091967105,525629111111810,543221297156227,512434432610436,525628574109829,543222907768966,525628572143751,244120844341384,239722258862217,244120305373322,525630184984715,521231601340556,521231599505549,525629647851662,525629646016655,516831405510800,31947657361,33021399186,31408623763,33021464724,31946543253,31945494678,33020809367,33019236504,26576785561,22281818266,3664450022650534889795930886299,66311590044,67385331869,65774129310,65773605023,65772556448,67385397409,66311000226,66310475939,66309427364,67384742053,67384217766,67383169191,60941766824,60940718249,56645750954,302267762492004626020765867,274910391472300,266113224183981,266113223659694,266113222611119,274909317206192,274909316681905,274909315633330,257312834621619,257308539654324,556419732115637,547622564827318,547622564303031,547622563254456,556418657849529,556418657325242,556418656276667,538822176313532,538822175264957,538817880297662,279308438048959,266113761120448,266113760596161,266113759547586,279307900129475,560817778692292,547623101763781,547623101239494,547623100190919,560817241297096,560817240772809,560817239724234,543220758712523,543216463745228,279309511921869,274910926442702,279308972953807,270508584964304,270504289997009,560818852565202,556420268658899,556420268134612,560818315170005,560818314645718,218839483159155665702949081,4107749085576597723,379611858025047785011482845,35421892403824187412704,2416744296976998188237481873634,295012731564574974149791972,27451673835331179581671,295005647204103767823323370,25962752021863695240977312612389099,311907879299243541086212333,23909610725211147210990,2416152816,4026765554,6174249203,10469216500,36780085494,38390698232,40538181882,44833149180,3490025726,4026896640,7248122114,11543089412,37853958406,38390829320,41612054794,45907022092,120960507810061,129756600832270,116561923903759,116561923379472,129756062912785,402469848453394,398071264547091,398071264022804,402469311058197,402469310533910,31289353326164871090455,33650536567599693697304,394124871286943072905269529,33945864629959086248218,186939257491739,472847183614236,481643276636445,468448598135070,481643813507359,472846644646176,481642737668385,508035851194658,516831944216867,503637265715492,508035312226597,101210296615,2476167837747515523381427867944,2525699946428766109927489311017,110874169642,86178107691,26714110299565811962157,37635807919851809476911,257527913381994995692802353,111947714866,86177911092,110337102133,111947911478,110876397879,295010370093067964573847864,20203726429766389912307142815322432,25475964284228668315065503156441411,473913975381508598435877188,2476177510334555939557612818757,494455678061052546466844999,3109936301521524854325854933320,115708039497,2297839181240535331792960917834,2535592586705838546639310328146,295012731600610359648588116,2060145022143449308805405741397,117296390357397353511685126152612004619517305622870,2476152119350389026202514690391,2139382855178826834701491671384,2436553755900015486631912182105,113021456730,116243075419,301056917940763964056211805,24989077512599129068293972283920734,2416744296976998214624686018912,2060145021258005580073207730529,291385511383846930658562405,36750364204313750999399,85080409585223917500413821525277938024,291386101679666085457367402,3060342529211794655077981491563,110339330412,102823137645,113023684977,102284235122,110874038643,101210362228,2436495720376259463441191375221,297423793991242605182685558,2476152119350389037211321176439,28042366043830084112761,229723062631056051436032378,30550979072081988686207,102284431744,3773395991840173693419877044609,696981374102783336584288512231770890441090,30551231273664879989125,110337495430,696979375635865440794415236090395668844936,66464969889521584183671066191439466892,3773388737842498116878146539917,478750269027835068952154510,484784271504135513069195664,3819501137640591762,272040926715923665818489237,2535609512110016986025940717977,295004909280271238586569115,301050571450086497807700380,308304126367774272855937437,2525627403204806843238224007582,2198811231504886504404969623967,162185370026511246986551563982979010976,27747218134252147839394,2535609513438380717716632736163,37783417958417406103973,3783299521305122794240196153766,8600633083084024076584563507335595,308303240906006947791933870,2466236504464184582819367489968,170161387127468202615645079795671437748,470287788290532664729211318,105505984951,20771653705709708188292620749050298,470277161668759962972721595,67797605706495997883648211980384342463,604411275099286884482646306721391148405184,309522645683378482124132801,301055294375075096216506820,2535602259293131225968621687237,27009186215327559356870,3723877189608053071708579172808,309521760077484981921518026,170161387157184808187556202357419348432,461828407236833154376339923,3763492480381354750471275680214,10304702164991478401066422056653271,111948763608,301056475002715806500065754,4120019211105230444883934450139,309522645611327497235796445,309522645665370692764242398,4129915469156687636049094316512,10304702166201142054406405964435940,2535609513290716715134036709864,20771653702081897369456455469699567,3050424501049752422387882791408,37783526058004213338610,111950074355,4129922732009881355041239863796,3793203041324257920268678074869,102284038646,3773381483992414502928971338231,696981374102783336583550588416830081208824,2139382855178826834700954407419,2535602259293131203978389131772,301050276302176920407773693,80427705397134307985614786269803123199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 33231193230531855741083420886799227126029480614780381667174311420790338780126175680740805610721399928263875401739264720778074093491924166426547727251419337205727333264034341517295332820250577085568119090443715600760279816817337132226728841590730415922593398064167254049568556488786080674062264498125389614949722812710669879315751733027428382365179953672302898143571874229656396766403394250610958817561265565404034705337298662849846999555276813973426684179455385649686177131226661432174110765745420369442231298521496444283831337324113219060794091532809010564614879006794391443515944164327768196713703881938671417743719074708500199192002176183028689868867773427020650015093998524741145644946653672272452017139292881930748642042729546716312910905576890658370634642924299738372124387732816139384869238962102269495643276630367044219190233656964877863021719985025519104559055760140440012106767033802074348507123017888417788865674745399460825636189321551642509958514801689791118900746774946745875269508475198857136033421379211378277506357601107878182545377000154762040709616443488978326897798579391181567517966168579724028340121559478254897369978381104155536499846915311680009626349001492802503712439798941901629248590971056014633375529960035030718976217849259992795523253902076216065949167570909492621972297030834527666788246062333816919309940418481727146357873485457806684205315995982534638033806244064203705455243956920042700030612339107849708963111156840675330266634611820388555511570445940610370393097119375169716054924139526689554701322206594417595301005820449921203247161387937853881048491517192926199199612306204258272367237100330755199681197753078471272462091822326901259371220853862598079729559090068705008661696989622118639360167654862213564451307371621432975475910291562015023932635483869683053214027912080955927022883243302760899428878836119207311410475538331601763162591497949945162558332362750933763278581179533405912518065829502913045950954324638505477868149631037411335018436731242277086450324149068993644718032080530202586593728243920650081617549617691620595391062802496927697204720520850181456488643786879073538651832464245454574762326401442313497479309434271342252616818474394957649865382788724215528014822302233670284158203087730786783694904826606733202698860576962257484474353004964028549298055800560909877186527736558185299689520618873255284985237040272193513034190959213262603051957530584354307253748216510051275935270621261454343136104500990028412211581446762255585610728959517632949712647354575167823154724327786479409494745306936800905908438244629811066577320903561707187347029719465853915825173375301323855773056349107860690890413943361932147373297623074339956891338522181882576453141110681068621219597320863488600113054369855165565744061002860105608050504397924883165844869675345457304455720872356713332147867849720401425803509729225719478656081978106362092947249428225519679512321732618234851897255223998215809201511135602467599842550298325014157715939041262529015134248826897486808887423927739666422086322328086561067896400233407907568743385490130126858392005993397241406936885372840082370940112402617511699318868353313045166733054682293612235385825756923776367671203348522547256615300258547863341125748003097661546099463283985664475160720248126194020478392418861246796450982148325824949787897417402092260545029759766029053477156686878176711975141629996753408226643874325593105011921323370582940252281089887928313638435055344305547649577775645482987544483204485831315393557902759382492504936830507653097244503572130247077811267934380859335715047575320291947791985651190553829832356498916433727419365723630847838115995608751388947590022032823116583314287274674208367529138379171463626417599500281558189602788779212756393294811107633777211428558389973755245679959075707696972439725738328325562683339606906379632191971036884965522472521643593063965420300409796392031924343106740800408672466799310547895641066635284742012336003322683170372863730130054752982402629975594930435866968640883280313461133605517706177025314119332699617818772667262725808871844795977223034492174309463429807339873795421921795730887650620136787311324056837093133333194035955862457969270005835389025772072343734088615064924948589855810532600973271331201594755001364363461103012943880627112690625544194)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [9817300338970708342938067867996672,114095002113,3723878399419406515654096589315,10385831768338971542009828030419461,2357267556681259363553881133574,3179184781248341435960600039945,46773449806549502104435078530350984275945695023628,309522645665377284733538829,2515715418195150098764623778320,2079960525695456527984223687185,2377066133794935306396789117460,2466266734841771506305476989464,297430878405763610013012505,3050428136091370625695795515930,2535592586705838537843216519707,2535592586705838537843216519708,2535609513438380695724521132574,2436495720376259463441191571999,2466273982050450724810612576800,308303240906033336071000609,308303093296051949375623714,37634654943360616010275,2535609513438380711117683921444,696981374102783336584288512231770889916966,2495908377567178661045159596584,3763492480381408740881655829035,302266581756288516842918444,309522645611314291016176173,2476152119350389026202514788910,571742174276351265276242215810086587208241,24989077542822864908519858592584248,70456386216624323759461067773664432701,372358007887384040822149696,2535602259293131199580342620737,2436495720376259463445487063618,461828554846790351815905860,59818018515166774244110451217749119560,285332469561573088397005386,30506011840789780536677421177147980,479948568225676996370371150,3733781910583041524623105069654,30506011848043778176238361639555671,70452816175774495827795735522111001180,297423793991242607867564638,101210690143,479958604479581744309408370,70457359891139638563532955323616924277,110873776758,696975387951878086046353748768250269405815,3060266366442401038075685769848,115168023162,116242682502,3773381483992360453135567295111,3119763659362643182769737044616,696982703574227489305465605738508566008457,84567102091,308312981777792938081489548,2535607095586705433272448357005,24502240263406274219370601326875278,455783925748717205942375056,2416735828444972180940004954769,696981374102783355927101626065835537732242,691534197451419366315262964140858274222741,195868859424670205243167382,3723877189608053071699988222615,101209379480,276871759909884336914338458,3733781919733707576651456385691,287750321236822341767762588,3723878398533908688737902826142,116242879135,3763492480676610742045980365473,2436495720376259463445486867106,115169989283,84567298725,379621450313938518376616614,85080734083956028483959120700346536616,295011403236850093464883881,25962752021863695313052498836361898,2535607095586705459660727423659,3109852876785534289533021262508,3109852876785534289533020738221,24989077542822864962569651996103342,301050571432061101766021848,2436488466673677724694029636371,253892933046530587658666959617190630171,102821303117,3793203032468739777818262508366,696982703330828645146361929322973008728913,93547345491900666420768008340590664132450084852595,2080014525801965732134944946546010033034107,301049685988345562901713788,421299790740226505421273586532342974245774491985099581306319541240,25962752089563983969367094224262138,2292417184160400770881067778712046640305151]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 847397803191931179034024209892347188132377108489840615132017673599993894821903073277001471181028000227341471565853839466579392046885284630017262394762581050150295591933617176207630496098301505704460364248739353081653845192568884546239713963864617177393261604941904448097070354990238544279982069657334559586289937954650302066616125239214146176292625784882836466445646248497995573989156529894480119545838210781016176985273684051564585643939110275566865409421587140769583876258805539809470682381549370302252940835058547914546691829362916438628100005838797727119258781170864115426272720981321216623402360005450513070477660935792164239241528935158560801107072386692219679744424722756116965781230028399401645757835884018372781094625079418177608252787532328493448619174110128277165947531673867098976077804209765469397919482513945580847718492240026920838246340169159785048304259805406075357155879218016969382969023039262113656228622292003497399080364470104750720013375812867361543075410815382917203857148803723072828627573630482911758226612252813415729850304359277813870529275331055505525367942376200454793229989331286775266891600738272008044926219512319511963328705934611282837965361908353637146894582938986592573079154771852115538104669141405229775327298328738786827288053533654578348358597667940167435669397716712216820534469989803416140190353767068245362884664688623824024094872414259046125423785816882773675283966625488160775293412938849904837946621111712532706469195734001046421155346710848129617073207321986967170614529112511066313604542485970616283650942847331387263062160802271572558614059034966534586085690094416831236386879825486589623017735249823222809338497093655759187312136154794387851502206807164195283746620794959157518116479426153017921142591649172077840306601560663908953925088845215942981340557147373984115576871020433731956313943311755913608282935725715645218444087971763018202096997300937768839951282352265238997179432281324234929671847532347667243282216122075326075196084675618287931744057513469770204374424032598383158149967931209147158267216579811945863240822149629277301350218074503245057036275333564569761106217052289555767685901104209141333718434191195147316914214038315228699526659677709299984692167294636467463444758138912158895924434195167310199916211032171666860541156470835677769915098097814864336345028278446515769005341758583899740776726613287510074008168972880078607109994229041455755822639833800827304939694152169637533717950008653727725779579981880219897438306626536877526664079305751215729463798120028567004377679968731121092697376661057560833465773234058777324518228830672339805284374410317477523161780165689188216021330589972214446510901663317296350336990545736934123886080635736163734329180127505319970808316652328290415374250422865473647191210336778670318602420714833571303135535574105457375862109046034558146456683461707696672374862346533591831282599244804650005393791746757211096492988643974146450993838115665154184432920901737001944028257929628422001464449624741611844663732863735428321695989735345354771453202399220669055241409892871784155477407692195445995136717198624859948379934815325080204128325530198601502920019599378497147874621035662252862768445175097630354722031773718099515258913066599100)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962752021863695240977311001515011,3763492480381300654491941311493,162184964378319173067663356096038966304,2337458098201018016701542994977,374776154674522877107835955,36749337333016075899958,67798417171261757632956485501488141371,257528946742000473762337853,309520579431856255230448702,3050424501787622185336264856639,114094019656,113020539977,86176994378,3179136414621700494063458063435,110873252940,253900692985116129179112526,241814238730091270764696655,109799773264,1822468994867658184605565195346,2357267557714277040480393303123,24583548243775866126092999677252698,93546141251659945929407361265474124881390306989147,372366714822651027402134621,116241765473,2535607095586795566837647447138,67797605706496000835523644320311874662,2505862675569808703868814103655,309522350535497500080346216,28272869506508619188043899010020525630899976225539382133131216280087827563,3819512132756870252,34831632655246777521262,3050424501049698372594478257264,2466271563903663596975080739953,696981374102783355927101626065837685216371,83086648750900355681845256572353123445,252695751842387430690395255,489630011036498777707058301,84415795448678549124482310457865507967,3723878399124258614864468776066,2377056458551455663814051927174,9317956058027188911068416241286539404453251273538647954574,32470161148251430589584,9220223581589710578770566136371729792775702976441353770136,30992789678531565876407676504609945,84415795448678549124518348053125010587,454574999821002989960434845,379620269776376397172642974,304674690433802035743036576,32470107067659619964065,114096772259,2436495720376259463439580763301,23909826915584906826919,28337117550869238256809,37487134778853996598445,35420667275173707650223,36601258895891119215793,20284846164662158320711406885868724,23909718829193849738425,696981373615926245292694270235690526577850,696982703574168056086794538922665426523324,34684040540910610683072,288967363785980987213878466,23909772878986988360904,32321614270791040505034,3783299521305050712447506158795,85080896432399606458278514808098428109,83086648750900355681845256565642007759,25962752021863695313034906650055888,2436488466673677744489534002385,37191554706249824998611,34240472037204135482581,32026394321216353146071,37486702611429177890009,470287197922664710911759579,459410703171527897864082653,2139382857244862170956424647902,28337549854633500841184,421299188261113437499979768178942987939838288760667039339954705633,421300192474785470155281029759092008064609032136477717436573291747,421297380333166107631473128153240603817671062395856256747496150244,421300192842632296295243580509898339449134800772161456267054159077,421300192818097400403121452999379463078358006379857333906943907046,421297380676519947170139254565717866043803592524618214019482129639,51428123617914089160659128295419430781135479450734732063937768,51428270737486012285989530696734037210817106849690461689746665,51427657673416229029362365492312893130988841842119837778056426,421297581396640940016664435404699366886292383999034179558642685163,3451282952444850834024420263328481653479085132828567029073850848908524,421299188506336672205332544259632499675879146557823717053700642029,421299188604413393664414922937254007653610553015560211727616709870,51428123599955156684303290659088236723284323852974390032864495,51427927416580684005754475515121351980918821146706316858103026,421299188261113437500916421256682228505877716728720127052395975924,2228553225847157128276899796213,32174472690159508329718,34535655966782998516983,34535655962384952005880,31583672463447323907321,29517529023204852634874,30108185121534821668091,36159672105764133967102,36750112020318482076927,31436639013189729228032,360275538129065881879254273,340930363327552033328272642,442483380261475680100226307,336094070185619924984599812,319167042423477278177629445,324003336069812544786797830,355439244482730615270085895,423142632912737698656752904,423138205676134613663028489,3451282953649882727717719901377858608204030704813722667995971320157451,285340291935918021595534604,406215605402765844656952589,324003336069812545592399118,295005647186089374683272463,297422908529495076428682512,308303240906033340366492945,1901697158710340250883289224466,279289906697023172663088403,3451269786600415325084507493251981622837486278898087126444067677148447,1257898213499540007081870234912,1198400920284492276967687263521,1257898213499503969488221246754,1267801729533547841065361478947,3723878398533908715125376587044,3783298311641415378067088446757,35049271596843900279592537636476198,493256788495342665231176999,493257378863210619048629544,483583611051007752809289001,4090253029095270880087980479787,4090301396164705704361229620525,4209078345839049337029869606191,113023030576,105504216369,105506575666,475112864947218479671547188,475123491568991181428036918,106580186423,106580710712,484794307758040261008233786,484794898125908214825686332,108727866685,489630601404366731524511039,109799380288,109798921537,109798987074,109800101187,51427755753132306126292592917685819567895055905676384997348676,51427755753132306126292592917685819567895055905658792811304261,51427755753132306126292592917685819567895055905628006485726534,51427755753132306126292592917685819567895056013767174100751687,51427755753132306126292592917685819567895055905581808742667592,51427755753132306126292592917685819567895055905645598671770953,51427755753132306126292592917685819567895055905649996718282058,51427755753132306126292592917685819567895351269758744510469451,51427755753132306126292592917685819567895055905581808742536524,51427755753132306126292592917685819567895055905632404532237645,421296175129659851786588921181682233900196298126910927284932121934,421296175129659851786588921181682233900202344379322478917783524687,421296175203240594951415332529444162291561658972470168431097156944,421296175129659854710127435507653759657057748450976373629154366801,421300192695470814350229517837076329804497646107353611932358022482,421296175129659851786588921181682233900196297979102787514631984467,51427755753132306126292592917685819567895055905581812501845332,421296175129659851786588921181682233939818843488093876974515524949,51427902899645185683257729419362149996330960968275691069379926,421298987491937620107522861365507073932545754455108261643592013143,421299790960959749602660632346553244513847015556605161836102686040,51427755753132306126292592917685819567895055905581814112458073,51427755753132306126292592917685819567895498843711334186882394,421296175129659851786588921181682233900196297979246902702708102491,30255578934535570724188,34682797512225863112029,4863988760683451744,6277775265501627528780447868123636386387699446628962669923,6277775265501627528780447868074105486484460334941776254310,37783417951811477476712,3451284597949457225024805048643351078730374929825039826403072828380524,4169536812676645655879899420013,2416677798529620899475105158511,19797969280834683930549271726265713,421295371660583841110409254950132251644521161583172742531299808626,421294366515112613607583161840999049479157655136912777991440176502,291385954105665107338073464,51427657673416229029362365492312893130988842022314400407754108,285340734711818994744169854,421294367005523160036965272521972988734990660124043557915107661184,308303093296032159240263044,302264220284781501363099013,302264663006639271734515079,2436534410725430145565474788744,3819512132756706698,2416735833167861145145346495883,4576066273292424594,34240472021809630516628,26043881732822558899625518589285781,308312981777792936201655702,34240327906621554660760,30831778316589461103425851427263899,231610021646284496273225994272421454462432937757134611388538210424799906764188,256319725251937743998358942,421297581494720654632259728301221821609044457496814698857743390112,286545674791597047582168482,2436538038388332704989446870435,28272707720497329172143402910504222371185934201756133005911289629368522149,302267467019816075650635175,2416735833167915194939288753576,696978715322273227600782983254887592301994,27156778182317086840236,478748793378407555699512749,25962752089563983969364895201007026,2179039251643550627919248627123,2129510768264001333967905723831,19798018798437139996771891847501241,51427534974989332715769428935506570005294523835938595084309946,51428270749458633877410248990903608492714643527896554106394044,28272990836142854035983048775514742886682826854239826729582488417939625405,231611126074022479984271182792186644081816867573404920567305062943692856628670,3723878398533314149815147075007,4129974715376321939257698096576,2238410805652363463629657445825,931097636385877561016358650449442142426562,231611788789974517017670140788547791565669521663543494454891206925631916217796,2436488466673677744489534297541,2456291877425353621063954339270,2179001772729533281170834888135,164842121859851768576711426947410302408,3109912123005168592740819736009,1980915648342037964773268788682,51428123567030448913571749045281126457499791108438075851019724,696981374102783355927101626065837685741005,19797929666752836502499743209002448,297428516934256593191146962,16950613574683404086865992612748328347095569875,85080734133484513781951772922246632933,2535592586705838537851002164710,2387033735443474937917381449193,3109936306392582184694204405226,3451292826476580078776195356072708126383290693658410081536270335874542,28272802101705035978517540249989545590906479375378597473361534254727960049,443691420259010822885676530,1743228743095269751715900167667,421300192695470815446757159248827069673808913573473547181415077365,3050424506805154587783772378614,2387020430027524740010880538103,2535592584787088904005767173624,2416745504574418062178744145402,2228558059927122110506181629436,593522904539841064509327857251793105982973,307092543226093552830649854,309520579431788082558932479]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 42199950611919738529329542114992903017455023088355370952520587845164639468038584396262162077068459165547853361466550717375072390450118932465346010901214397871712668385068041244459637582628179327361379822219417709092132238527021497329529974993601489329370021645038566749065946299874700316791078861574439661166975128265117061228591822281947656318691902836470764563328571267698176972119730572430766525450078340404675252250453611001163554844065771972197201299201868574387761144942586044095893818020395922089813764266073986071192466788894040845332649753931308697277850586779049647345787495536768400877578347919092677888214695228695023962801520076903800640322538072375716645051871109737980782557636341210716046189825233128357624255280977689763402202466027842942479350985218539277459590075474970266493540768623165984591188670758700696286335499524591085171271133266897295612083119889413332536339163538153895393071104481958019561275252472205428890836872900651952203233252335425783343525462793175785295081533637437424265822456240548930240942166716744369235760700974836501666868194442406212816829742714504038309257713072801342976147506673901379476620787636086617767595018627565794657138291713415563412383436222832648342298935418542307446873109488585805892303372992346944175504477988141343260454419364912152823085764150762806177625568880096275524524352101823062773125778468065598739538934600943734029081745142146033953205035068363782900780373392694491166786555675066950755786474594404536153726462906099866967474384669732628255804958632834322335576524618279666827089206414790836627235401566179318667874997359849982668667011401604257340749545154280339732494212607455336282633806210455410703978435487449366368571507920933631138073358601862135271577573833288028686643071091454154609411090660415823618676597180789257688420588089135226467974267154387558808487865305148660656649262960100142846254536842430930036692136445021746042573372900567349516566599156377708686421996528444124029718280325425896751765777506799367095089757188985427656138628086378167894425191683316208465094991141473213912113116054579297693226843601049318687094804325200588455066213106005650528222605689618277557512346025648607989311832120519619545822174580102519319598191208032005692668204145480057924868955118636919572126585425293082902415019358132051671079365948990368555668095973277147055133843285717816221361611955712216165839605336568177845925554262498396627491617067803251586478983412813830615827386850912517504092689689653700820543423964161354695759623342574185614587573300306645921442070886495687444336759063658484723547776585996369587209571583306187446851652229191942991874672026235550201694058325615254573375977122697851427948953079600197794311240731549857153529114578887789637199234221946587142667630591944206729149323764092026303635298307360418796906337547545506418587513687239536074671409854292387988347221515056263095256426169344856783292691348484121861056831249835479628241767505726419816732783162975709277141852460244129643451915698199461634062258337270231978230702581029423078183281952706307448668383020277886366075824288391155299000142134709503376148729944140471776784298833816277042891601459203553085203346395971793569608777780615690949685922325256189436571268628830127363224307522095925666601764296887922528504266438898998995797108873094766792840378378564662750127440517563038754198360990121000107289251441071249007209222120880239545768384137641421289370517384424607216927298740497543025931219044669334724309877424821797082019433586969244783850018390383480056350170450848147207453612426421690243467513443913237355428074005534715597458961374581071908203580848061674254438847930429019485657609848532349518525483167022581489543371430588782378401639669984677483594391050542107509079549964190213078924725719130734982607562640368390211445244427048700877064440233459568229374272937237990780583244949500497005737461885592831396524)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [17039762110298981498460749315861600842341094912,2387020430027524740010880669185,279289906678997778231399939,3451243450491802530673321440218314837319714673998459154268873737770502,51427534974989332715769431594530538377133196881775461550921225,36601637270827585771019,37191933081186291553805,2079960525695366453792653022734,36306615475246240863760,339717010757789053105083922,37783490024808610928148,309522350535433726526887445,265991427046891336613336598,2337458098201018016701543388695,309522350535493106329851417,3109858921414632362678089487898,2337514919485481402737951381019,304674690433802034132424220,26043881727984345999176293940336162,593522905270037535316515603550956085777956,31560479239759029987970100188419622,10223285293052291856124158849979946,26043881727981984815934859117729328,4282227697371994104678583400641466611057956410,170159439808148142806012631713741018684,170160494651914738054068114196619859518,421300393979592074795342878587476701009992143109138427761095218751,22392978635996709780170508754622039,231610794817167653731679400093424022252222865405249074186690658281849110271584,64481527941968846306962201093099468943267087740358485071828587,117291216067217618419757989511375169434893341103743,309522645611320897482626689,3451287888958547317572661370449468208066903551582507023980151004599939,380168002392596665094567311982422365111180523290695306,309518217924197287228905100,421297581494708680548185415683888432021760065313492956692736251536,304676757531996600438593169,31878856388623303710364,51427731245178831758965848940777290591731527451077277964965534,4107742508908418719,14318232778873845319928531810858422722198738595,2436553755900015493231129433777,421295371660634727674596259180556663968672801213860799095785264822,7871657427312467426329443952819175032499585038928299890411,1822468997229237788991648175852,421295371660634732424833414208568592495008006834744843290851809026,295011108088942715088803598,14318385225374225900360167534753224665297032992,1897355631142237419369917792684901513415540115801115022167053566115272692132615987,2535609513438380746313332135732,2297837972314715717163786213173,159526183382859106899611762777817356087,11419277493768641373424431439905209921667864376,10705354159050819778093612393343774894745720639,2228552016921805903403476981569,231610794749749679080676491470997031848077622131395832286536633443568806401867,1747774652626075553698970056363680423974764,1897364678282700031765295978953383772993154355268687201355634793373686455543928730,421297581519261535373408319897602497084078939321903096782266963867,154205295978110067628972771087208683421,3451292824869323254492617502861492897279531008163734445214902487750561,960896415115663147787766815789162425323825872120027054,1303830354052941013798883969005005860162031027831456761465032823945892112974066728490280916914,127329198869918587078728423003837089091255885257561057902693059361340090151147119949354961,3451243450491802530673321261801464213171010150867921744710921416611798,291384330431876630674151383,421297581396628964471266891418051304080450607371372734411932309464,573444380658666265551474892024050208406652908218520294952570430366752790402227182374883797198282405976053,70000534789117045224587490853522628417587417400019953160589570743217974453300444903683638643370891263]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1917580999610620772043489490819317401632411557172291651083468432942124211819073970419096846099760979205118691951594823243447084862631799462141909178328578678930692253661070713284922506614778863562831285653194507461890455941516805775656421066630009650438894506215130320820506056254063576068109000884040282193612840538069475225777926479617940683114636806981016451291507592852027132416917421787574136386280592798417222657831000773769659037587231159646874887771016830690483310770534125903289025996314578406965211258114304511130220162297572736352150145821562179931857873468459751210022370131006691505168244148058190511873032908606844400204070801034848047967748567809556345966738103001609575675782753294200147314945438794418119345579181462985311218564786415779569484213786856941621671173326308315354178536566921140676236261919638727299844277247630761985712171561917936217281736914436403860917647344928887071105134273421334798617228239878853204554644736646303818248395611092342347213306255236374709293301381162969462912741219433793726281133376993528541869120286073347681760729047312413080932250056264826705843336385304066074390320510794169789759829081817807493044510270318630535230533494203816955804047572081867215403468602955656971385540459920970339646231316754140771016215128929385721086236795543957270937252611124317533697396900698277803840591962779171440706722643656955643890037313139669814740745685230369812929511552171612999207205227116407428843103904148086157879392837702375750877083456022195840212854543789472871491016906540454023904516312059296077463911720766809013716315837407273566491342027410140791192420725546509800805288028869031873354941698511169088139725557056002559530876300831549439454447358726635875664338494243640548971110404973372463186193621499877317942503546618706765158493487496660427105148677725086196188843928101213281134227924373729276710737941190673707794388627301211217159829952140144258259270126043713069907142214168857967445442484966062711415741005979756606125181901521884428016840524826987254012315840897067033823516396692269264133092664472645231033043832204246898175184235036421717704882747208068913107277514912703857160691331900703233025216125212899327334782149279381058361039421157617465709835674517194963447813716196763535450344177594227382476852724442575182606949806432821123663407776539879732921347695714525510100638152502275335325172078332367784876377176390327676730280480214487286711051483291207616074395788619599793779624256350553360651901948389642197457949035231754614332477102466988855137065993367829153991595912173878881171945773005166416900673568801059977737038178378812888355025112944673889983512762230901273744723357637841150120203632500686343231815860161073491622684457633202960210749848895000052921095054578221926375168642351613351562830047063771048159522334039206754920069413037925097903688327672829559336426583398355425616865247755909354175292883426537991120264528919624689281509091668708838470136913477205804714152437512876553492769319786093464732095331935145494235375755765355754867860247898022491589717707328182)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28272990821331906679473493050844351958218063943324471534765742313625229318,2535609509748491449034037270537,12549966925287287764496615141921415237149017005928756922982167134994306325868781301362194777643032,231612230420829598186546837078518758159569801333201142463411136217419291826206,51427535040843135259898755145600031938409404332965596514097183,1897355631142183492892756770250720986489620084790647511678403080541922139233065000,3451264851090981460629641625161230341598551341506957251483931604129837,117296390357401341439061396144050761128065162090542,117296746984150423229625758817052486823390936537263,345601694843304233347258524786789875762343050399894191335121240141779643340984,309522645467177120492656825,7871280268180495986063493331612115223798005664903854233798,309522645611320900167080136,10680978267364521733171611222395150712428284189797315206347989303721855010011220541768441518856418,3451287888958571873421737091580801139499952848984595185818755390642463,1372168059019434495408285150560222572419367,15543218847946816803903005771806446589586132020968225250318724546405930399067968346430,37045314008291889781056,2436495720228595432264582240577,19960099794970422380738226739779906,28337495925805704812868,28272694247106615790308889188587967556844987281713272631813925491417946444,127620979530566036837006165345318181202,421300393734404764898279809965168412484170075657866724849787214171,3451269786801184402118272952297798297275497181001081471881301596707165,8544930113401492668062847714548803610901728279117932356554944464694338178573488067583520621435300,5397357526731373475494443725714463767805499813,1043082289233580647959982626441430372000961390257590143278777309282609690623239822313132104111,421297581494708679452059187685711243368996440776280691941123168689,70000067488985525260007258264225954559462689575346416794708693838247593081763893604198791984578533832,2297896001934901052658784934345,272041074704264614342400460,232141208373131048906299853,295012731672674566862412250,47410091784627241163909207055001980907061161289114723659684322,127330048802390277784809175242640214361670099044072918275257369639927401475748652053928429,421300393734404765263655219297894142035091283836937479763770350063,21204672261384847118499789954464253969199854543233854610704019597249681919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 15111167408640504730183266100356997538187131895540522835692933061239348013023247021938885458839453823539204909051377686113734613926562139784404894070193140324575732217811292987821248367987762291492967191078413196221664062538501341367790215948660109226149028210454626134325954350320613391220432284472481002390124002163079510679769744287845987771148853497056113474197457264505660799519425958851305486887509190106669754249876934813213732212324815514728505298202950113803769261899276535640190762324251706158240150624603936838263957445903388354178060710797770016785221458627976446451151676175413236862731994921632548622023595477209208138893813840780928653648524686585606098299805544368318183236612271888412729873508169697609654675854931040332576758111663843166792723520367159979931612101878708509814428431190068486145143676969616561638722971764011723005777384701698097198041039655260606654658570661236058941169325492303418302738960573732817843618389436111921123662009110762393779607949868683518474012601932457326140639012039374998281626004670872750607345217229479764848327620285298104210906720913640388228038538346152578764566636067406118785158612153879814302776981459086674079773233931219527421753678721704333832223661367376086019919964396999664815967371705682479214290961613895093974761974742159064207441626706066217762321426687373093533703143704773305786715720277578780256163655314403589145060830849261447075818195213352844083947206056244533871045702275305676625617551361512055640278483434407018139739706944332079814991306405531282983703296819475777334192487214009989443266343015934660219705023602187224293503411311939532736983146817869779766528783666603129132491853245619756786557848251483229114882486751784749660624378955857961935961747096331579552656510546719345645615271504025158913675710182164815957092188527735938480319223229198363868227491197274362540984058233753329925944822785630163651517525547617378158211584430775333203665474997726773252314235897326633861200301518115774459553886810866652761694465762444963041143472549413939573983232256545507035171542716326530552607220383374622485150120686861097541994530961841846906164498961201973139321846991686117584846348570168398447087924153420070757001547847197258318538277245676612876294304215472860725858661093375628520546802740356731981039524407474548414218717513833025891920476652714483047852221264665719707957007371028175041819849275643233385928215822350155875333894053223084750092337618306830981148442910090707623968575584766559108316927797502193087690123975945809359313850786762089555935859803592316418943621847238317495664111717918773025286034646215452233791541479160001139600070288933162653333557670765979814236557546953008772595054490360351691431876438799999152151929339778840060282320138434945435171519031614970915424884910464136625970878265855782240793021841039913232291103853548572131584162764716912156412859804286599836)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [231609800790381652116978873914614449245602234105919547105693877224235808987687,1743228744423435342615979432490,1897365582024757910632691134253716624705338381465847808876797429765000101270362752,263883642161099218228120454721857395330,25475914766627096899847911732517726,3451292826476653677484869995994587983403725745587507142766798984059762,1897365582024757910632691134253716624705338381465847699927186704299232532783668121,2228552016921805888008971623343,85080409585200949090504828480282991553,127330048802390278226574861330570598037083808259976586493475628059661346201745640228527084,11419370051898426708655059498965753199042993138,1897355631142237412781270159311831692818955259036340135907274902021170006200818679,51427927428553305597175193809290923262816357824866216901483512,297428516934256610371116025,190000304995258620852445140827564728106546457723733803391528940956506678857046181844032511]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1240983347652296937394762032905971468274548548974950712113031351836910721082037244510184035478905899410866575816260241445972333311576587767794334868594386589995372164197880616185520844451191491246624572283561740231688640918951783254675350953346359405102586277762077038010621999300475920228816348345488395015682737832138817156539807529038274320861488804405341443292745879110473858985808216230639069552966454161267492697472588499085020666871939412218484846061362611974956300554725078656379576974623547421590106438365002524185549202803504150923999891426384305257673218892545437638892164887739459792313069973567958538150534305331683468706083868146690690438478933410574121634645836492232355902482060494485935213196295871290433482137744116392390355649924294412076570381732937705487287984641330847680741659946521135568732420833393558306667928344024984743599415246794983733026221477399023133704411423829131523400860715582654251106033635407770673737926342907683649488839755917648070427385656189975544943258120319635140226953397321146279691239233027954486503082531872551433852685301083021443051896179605921367234742547152460276314841920952820062508651923281874885913178284678579063734547465776848233703048091296341474426447924351270516487920601709642800431743673870739717252857980848815398036851970157931672239772484610222697523744255340530889278292172198330338020114449672164856430221366303035759673543990901487516304645041157093082955750520796226771585250255313234593477935710079251423661943454755781591463778250299054468715175593946443761730898439081271236776959908332977536458758161783293329105434910614906271198765138183413149822816518997534251728313172001006662760284757934238545292708941967165594686606964138992903035892737520347785114159652944490038625928967329935979510315853002780859599302181051959599375575097096110464393756843597812943178063885149938458565343968842158604663089025770942910731886412478082405926391081510331708550756388595192815096096052794913570234312162969922570035730013822132777284497330081299781918486460744961797208856174281123858852862688001123125749684335425798821003601272673005929098575259456191634618717647535247389785442105989073495400406432501280579157232822220605142537973248329764840548654545945893919757146886517769832745615197211590600947621924752161941846730026525795842256435355197590853412563801464743431403077003594594743807927331734541541454313101456467712265904674566471352611564912080701914381729442673849287607312158067551538379942218009432143381944150671266269900064571667997973546170808475274031004449632121130682022933408615573126236186915499517683420490877516170647781221395585446480082520606814923103667804700660425959143328522171020977845249019006146296838306252259478718435909020984497264072239103719149137656799625747444039044467868180809993232957105850877532497231635053680319686019482864476555593794300)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2297893588806168727225953852452,231612009524506580887779679474330642664225876643780236807517692047078011673716,309522645467177110828194934,2416724951802412899960487550098,5709671415984413272346382717303504695588756629,259945322155253498645159062,593522905270057345984512122461195089157327,604413935096909969432821738572785043840230,37487080986365644446952,3451279660431228274441850900556455757979255782938784865717466751704298,28272586389215178844850264207305021211694223320288299252278131096984886507,27452052210267646139629,36455018197933184130287,170161630486659582732609424935191780595,421297581323069177414336245334824453705379284242332892625563426038,6277841126977322868477475369268335053548948467045897739512,27451889966313866501370,34831632655242214120700,16815458862395420647610203855046720793802677508,5709682307679990324041012639184874701602102540,76332696027358731559641257202510552594109107528916596548771085,383170293469302626178438982443540096855563589954903326,59818018544879753038652850269205962016,170160494651919572281481047196553911585,2436495720228595419067758452002,3451292824869593006640191668687132147969490712129942782410935779073326,28272802101705035757739398007954300075541968107168548150604586499135905076,27009258248725089688897,19311062657428357257328349210713410,20771703216058314098744732218072388,8544917890190320151338543032298974689980974792949270006504290632161533444094205240359192278015370,421298786673733920219952502509332978268952121940769636922493902229,38482889026172610691222798805775436205575399641361925868103546598387443160122495635538175534737847201867416673704,2535592586705838546639310331305,86969696039657153885121584999677923820174651301290,3451278014324069186638687481472909240112439106181484160918979687620011,634615806128251206841987725763265886415280387403488684,2582552816786874638096278296709500456591631623653803691120545687852999468672485003807489166692582237894086530065101102531,5713828876891516474206007303748021874521020881915209522631,19148862793258991468654534812245451,51427853865775283380149476674242285433418565144694274055413202,573439732583949129152819842345447734467705594875801004717116933832615381550901519135112848835465047907803,718440598670787460378778805241983524611180417218715107,421296978868305405271504398326393378671495436288298983790998855143,231610794817167654535148356372770637623376577693833317682924285046582257524203,5149876400598238099986407676095531736466184503417579566623250226421233,210798329166976622501244931536534558654022490713774966325297029156427731901951]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3482514674503623019686505697670768245713725768637387469133564873593970138354177638990826407180119878576741208648247134325668493855452014177807742291640693405584182992468523845930289419559028516452647952556463987050422983913069827251654945474153521487549337371640634442132532059784875140413179024308602130278783459104462587990918122031448981640486319713151996663747125132201584716438704085750820055163465269520224702412127636204312037426236051572132314308221576448498098881740865352878267689666226569173785477243245826536485240795933870257181919587493869400677363356801350992822844341598213810017742115357574086794469217585470043372871940849422942838058862817652806589263914465501755960508709303911050434047680504618687296999770688563978340999237967267933806646082755491662903521260698675784830186378552686680052306175677952493752431129664249730099045650914271964102698173115593126821691472908022813022832920055224683756449931014586897630071984512287769994232173774400116334814486083622006890789933302962342709392329039390079463709781606199479273728955474120038971645860284205219691581190252954250206209924596182228310886078022088005063508478594919950589875787414433199211451277741283839297804099626100898424712859409303052100866491920851628340607931763752205932623113565742043691111542781374688823438980220435661769472386927241235637555991747956284710924436601155891241651736195907250227617468530095736267591795916343062629895313672518501074956249547079943478842714766532654238854465532159033746243518345447090510305771911259690793303308469721490104204644708547858354186138938008020842316701571444715961776717704002889921648210952259112473027941574790868671849640002706670231310349064392143837063962755676458175524111853188176597944199847472881344341641790165555076246134382286332320546068464971238525366023206322468155743709416920416652953621807989695059591863684171446774755023058766752332175399880811110205806185846454283028926790090667626474770779911146071908380529606033586735852886346149813857977965077234883008226285077950371719913056611451900539792470902430937449968697567321400867518559272187258584851985484813029391678861406269451936427183131918352712520287795271232066114605594328811590792601075033119032452390829378805778432195125726666326139403174146464885885342194612932986168169274112907117082834874057904736952690650584877646922148631577316309910959338027531780563675507299711535235701558008907087227178046555830887632722462732146301974454325789902538246652041589196013104724657836613407850463737131242377641782123227728748300604435516735590869490648249634319160320012012846520409364426065630503259677637821843027005454331995564797438523218050850994396523744916968566205494654115452529275212305174304494702278360908680150867027484702178299845205098864770106362191560292773753861306898703091928365688352373795073192517300804157895705817975861418104097131997812068390509008295257065136034097328684535341147815050320231338402036509920740572)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [217136452243803048172959317003938097639453224455449416597134113159162679467622,230931840426270136929820346,28189921929233952087753,297428959638095568348847829,5709682307679990442883256410527326901273304878,3451292826677398306431555728671839501853298639967421114337203164946238,1897365582024906244641814372443355511248378518971755933281065212315501591402913750,24989077512599129068293971209986007,9768276328488901184323654626763099098084155353,3451264850488379771860405730625298741363289057234563752479536199376860,307102137334453929353027551,573444380558537795192143464158275254839897481532429044905366005040306231226042855792843853888068145586166,1043089252548173741138798956211810393135522393789619074378289176170543802042985455117982375935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12960672977996064803352378444681575744435466810521194796912252801692564365395317125427533079927318576835711074025991612019852087450761616437436307033509072856221091657981178495805523837489270341996130230594092089645475425324413894213702796226651500008393827932956752808431649478938152889267097639266430631385060171301576277909172623768331917133295725084720355448197996302234379764619720441396157764557608187604438565806985726503074855822862919853385396833386735524186201335760977186293835763952972912845982455553761782936404547192179479026153871196070658246816930415482461881948424532111226274117173659231803841274158621742243650962287045643806266761086111437615698820008510561759134134710571111458610191889588968575733399597345297311347111253714396615738445100193359956446673906019507699142788352254138865898417861151798661335611556540939856367044661194016483122734965621663136805989583408725691886225078416316272804247532310616392122497450877861539570652007555582477841713220588366108585557682263172167379063329528535340274403467061930911024497644198391780132436119398452527519199455484458818489030578071738081648643089434899680439263906392443676415663503656866241526310059625111543021068827224776635773331206483261139412321870645699135153149361179217498632738150990278474143290097746310424646182170013586655935854623994999718631719769897997111569136655935626013736711014013049563323681509055071797657553214233846083982046615666375012162841594668560450652390951970225621865902662488298480141375157269306254901131694933042683370175673673636281723549962590559913591386541276471662654454490193720068166211878397257244061013280921914078489494108382000767401343046902653548709435662865872631395680001041839097654149939985119076258340129505372648379807540345830878722171263837133238344363108626379929421629738797408804344723938019328499987880375677847816275284284765093476927061445061295320498292465687340495982439569331328956461012207378859543215102142355944930741339940003486943151520877357597829985800763756502898829065512284940089143848848817359393120280037090194618906405020603092484182653137682899195400265040650264695384207995047280728799971486754017743261730197529629501501331184823419551621470759071733323040396014891206278337019290504042363878396444720824062837790560482826119699240341405955333588810701565144275696601283384602610544393801690324597255088955054341817915837079562996900138670381238600907058716825177952794218628514042383296966905433447892386343998615589172584712865296152787178673434917467059294106330636540604898596801315590656516693972420331908283293402076630264381804259029957529966011943564321191918550024130640097369449245122711965178612643221967180378279284912131211653102500786479800513098224438034803192062675910178618344801055771607744242916092372807822744658599581216147346507790576332009382058598639613242857138295178194205742342104)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535592586705766480249178595335,170160494612300655320872160322396889097,309518217906306051203833901,28272802101705236625072753151763371276667591268780014145211115087542493237,628608254103506612568437919512816461300472569293975172124856492381,309522645467170511610945886,2535609511666376301565629473178,28272950381409494737277792904581377278347885332492704688417687017465586171,309522645683378491520426492,3109856503562993133419739554301,41966850710763065213885528776144401885430881465720581186627787802061971967]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1293163709975067139357832794708388386179620932444073994267738672334355679631743928045987902149942202287242737981586745753411202806834549491013273382735540883264315594712360553530983364954164660061217209693063891358786633570875879260051749043101062170354523001907632693550780219830065526231983651526122644199158545644123582904777029584935105227152776186592380790345013921400092446857060604159840192591594930655668790222041912507910324851675612770808434876538652105318459714118297506514360752552955345920813098329275177234342482137248710717576614660315456241502969898348701777129860432423434542095492656806976441831805868320955958986947518824702236300843357874790420709160855951722347982962974485590636986032927414546343073730486312684695810241968502520316503834736475299799429032104363651037522568213374318534627524254493195256053488041929106510037334830803225282297638498288089035191406318133807367218889586800439842040418678221492391113444837403384312939932851254979880906538506376349445722323887152337094397179213533252962138666089062337195810343572634791606934522485923074958804563691994335688386944395751649324660059999860802342132799117343817497766079147491954378455997145786927443391420603307894246496650108037764226188303907626452577596333271386634845567607673096021311237631878740510535838162021987313576024344947614685624127932917670407561677537979112513529793583243656337400534129083937127878812100288335004996303397157154881856343912596062550746327726791301571393198777748522653551119682660745558702881236214320488036755456446930251058821928653230507974351307401314438904124562358623606443513938051361166104427744991894431576859077011144546496467260869285112232420957890327093210856968200160590021138611730197442347875503247989429729167374611536196053698084907771115981395725015530477595789742341952575843370873291482237737849290917996675966516544242177866072834471936584969091538819649331927834745976332862726132851978841770614216841346257084294509815709356958936206968503252864277414406755188712447249287144324612406348661686642186284459004582279170044920645732462656075197217023067395681137367802709039734551499337266081564562182400320285371483739944209268188955125404337802733694171077015038312646982389965930410271275700921289042090330296411942237305704381046140000916297358987739774264183264933105515583221284267347522917348417101774729194578541346637709231831825841334840181120029170495993530373218937523623543747637348260951059532541725302326868281029965468555519681172387550407422359104976409531437259692209069583540978854202292613674565828575970028236576898400951708663572167583075058081601490308188919467671819102535672481412136468404825184765557793816401435926044178520380624319491249721973924673554298464085335301243628807526755534850382444961962878414370186437632345881813794838561436)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [10225193418219527299371861103900852836386578946086748234257,27156489905753658499606,1743228744423435303001076015639,2535609509748473419229479871000,168822178809387606603971444087015481882,2228556849082877147605302125084,309522645683378489909813790,231610242596570197457780558700374127026872291909584956325204019788667740889631,51427755753133402876941456653731920294519704752000678229320224,696981374102783355926363648201103472468514,85080734133492979066594167933251494442,2694010198065413158121932857899,3451291179163898677754566938858897804115931614065889280790833806058032,285340734711810198651150897,85080734113695610434880810926969332276,259947093583189105867268662,2297859734160186512993977934391,276876482852898333780484664,309518217906306064357270074,461828554846816746537984572,51428074560100773451005447501795247193275264104008110264689213,123626479682905264308842688850356740671,3060338901991577922423774585408,3050424501049752422387882271297,502932032605588156948685378,9367738265731277411833979673708073549715410738048250159684,2297896001934901068053290820165,3451254975652960747789710885599569960643735765607938254215548778193480,691536856231969060364920366684918390989386,421294366515112613607583183620399760415004232665791460686496670286,3451269788006535153669527506812231318500801148123371814674642861695568,2436487257009826217531498340946,3892234614885201898028365324884,3451282953047575200256771736697588432670287294825910695228198928917079,51428123608934622744064358188612825780948401973520626968044124,4050661917871631396599383663198,3050424501049698372587767833183,18243686561005654557808087485114705637470839396,811318242742929391389610644408933102920293,3423140386208719463,309521759915285021760070249,51427657673417324798756661092057181535114086090154266441687658,73112570400034631188710815706995171948,421299188530856600859186765993366052110284093495723591390371127918,261155133526676654541415024,222466703393909317098971762,421299188334673223461542433380143645243053129574366517204767613555,74445774203715787254945616538280206964,2535609513438380730910772798069,257528946742000473762341495,3723877189608053051911195861625,28272990839433260622442594943796700808364646969782843964383862251589083774,421297380676507972720377322182879318181617700589506473708588769919,2832594202537151925979143676544,421297380676519948266265482563895054696567217061830478761431540353,2456300343153096226788343456390,24989127097901136677734560738091655,231611126141432219679491709515107290042202277559906905251363988943331439026824,3109856504005751019983640273555,37634781048553328583316,3050435381382074904257051632292,3050464403865959064571037164197,2466267935355065087440246285068,1743228744423038955458549031763,305893801954896804196721577,25680299837352141431726,28272896440117972473304254665266566489554367516106211331301747177685394359,6277775265501627528780447868093925825297240321052502270923,421294366515112613607583161837675411532706443784863022358589744077,308303093296051953671119822,3451289534462810393643796687929142175341740619605715673361550394401746,2416735833167915194939288626131,44214974365894249751705042562472903095274088571862,2535609513438380717724418384855,308303093242002159461770200,309521760131583148199027675,4120019202840080170391631832028,28272909954657347928665737272250879399475726846741437405166691052084929502,28272909951363928333382180579693782451430696445915829701828769276056970208,3050387024349290319090063025121,2535609512847994848568916419554,36306507388855183975396,301058097577522590191428581,309521760131563365848556518,2436557382677474330519436207079,2535592584787124941598610727913,2535592584787088910602568508394,3451258266662173517812742538663942893186030925699051488388493765649388,51428123608934622744064358188531626809427343613738369234117621,302264220284781517201023990,3451291182378069038348411294241391971857897468854263315748402922660856,6277847120231277190437543724185989600760173739186572370941,34979170576848733152254,421299188334673222365773039084543900954649004330118482776103986175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 701403411601192366891367601149794504132523830672315470655406523963091109702425665926043554132533894302900988586113207890501708896952462151674308229004643318593603365417634703066599012257105620547426211701726861092589921644866072559747158658405195445729414691700607083321981464035054281974901332720673372155163178403080525946705973900173593848989603447086240612136287059260684121072068701526563979799461536891605023521775756040685847442262845816682213185161068573774310673218046864132933489273685968264779453649244898272327763318409713113970652399430520775602158335050280888169352985144344282810533674430577226434200195707824896834862714669074406190248343961885483877373587230186700169898486666306867042540972170430901150376698666472701998000682782904969297926231661836538889644298026649581930874511681424320599975723433495847674214391650276890446412594762953702004504973524500728143088848968476791388512346617199382220179950595155761223985768877378085758464071863535372772631979718559694422409385237183121660193297792717608307744988553966591593556279099787678234724082082558242788397407038081549268921786444064204844089861675233691070813047767177855028727518237277074631339784308835612003672701274894863115213879843729096208569944194290932438481021863658015589942102700911614232496310790484055711818821333565929826138128834161377144834374936255025014303380482535663358946217447836464338983655012241375801476883439516276293285338198033262575586440205458068126199770674382649549421271429455416281392849426193840066790789486175065233895685404510766951669754266279854417990305371585347656947839472755447103441535788038633676496427505996063416625865417054931571761646461947033230888450729501479002764712988122840268903535249004392030275712996302672627205918489545067061483343621524633082128625635680477586130198726506501311549884305598917389209463962922208494387824593336952157898415509309591315676688438616796023503938894158671830290180769268775081887996505453848370525647581609637990453988068615048988676077181307697452056067969342162779422356047646969445529865170787080378011113348543939543199243130775641204599450433039552706670607835720484089249265644404810207336995279476621039681287482224081973442392892187870532298364665757434529832697600391638452118120954263375770129203260793991306465803995485399773552780332249870030250352813552918039599182225758634397476796937842169820031349275642096903243474089392622612581717995969220963966640516894415202274145813182250130846972920990518101962099273015211077942734988238590114149096366109582266903086201573738991695877663561900007765532856599520255050313731395375468662703268190880259876531719804564229118513446313977332458536010145392733547879559833139149412398875446766038406850008738837673878553779946601726319830974395178782498619835819361239721250063119536474558160556662493143352966517704060532960060344075477721112573847309423241470982002246733827288243273520177475867227802329421141822382422608308270159031873378551829955685379398368838621982572184048038198816175984428991612854223964741199871793464280833982047669152373216181141879549358363924073128679851420111406330350629719592567235213531626811902165588000014511278069)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428123576009914839528345383540827220494324345313956359185408,2436525943521749829172438279169,309522350373304133230175234,84415795567531677508404396564602954756,2377054044537694143155753460741,25533338594227804316679,2228552016921805903403476591625,3451292827280098167709070291011514636459763528286283097528064191898635,231611678348548056311641741172272588546040586340805737626984543031742667564047,2337443590648406740186889233424,295005647204103770776642577,295010370201167567222088722,19554600181095743409634882762351640,74445774203715786664649797383481402394,33797732162838648169507,291385954159734693022901284,227304768017763046341256230,3723878398533872664338930377768,3451291179967661959984745680387833322767913517054238291144275748332586,3451269788006388001166318203083594747072316740732384007098445266822218,3451269787403786234566273668063845203393522439833352062537597313229903,28272909954657347756984328501196272954887179893221398661709812673568711902,51428246151702825047622274342938301726591521153343717803173087,15543196623104787459715046960528802560993136729607091794083720702376169378615785825509,223678285904993688700593382,223678285760878498477253863,2228504864829659626215131325675,6277802215958667201816519400535293315692648507220126213359,36601078573765005845745,298630948382921632235758834,243021246520722781740606708,1822468997524277513190264513782,297423793973217213431915767,295005647150023189973279995,20284826335851861729320266833143036,37634654943364911506685,1677071026637774456877597154626454841763071,85080734083975374691255843334925362432,299849023337181873363264769,213351479155282402505389974711704528134,299840317068524611945899272,227305210955804592599901450,227305210955813388692923661,421299991901775067937472500628849755112900224080771366130376123663,37192960029470452229393,3451289534462810384659580569429896593017713385566161043056149417829658,30698553024673011180828,37488324131611509564708,23319422840687685051686,307104349556640688754140458,307104349916928658944435499,6277775265501627528780448111532358670688286237656123581740,29518339688731844584751,421297581494708679452059187685711243368996440776280718342287140144,37783417958408547640625,421300393734395782874592183568558862188109409709288898743082820915,37783526058003408856372,421294366515112613607583161837675411532695562714616727747635324213,3451278015931227928228015015751864143403768849269639167066434837030198,291384330359841057743480119,454574999820961199659197752,295004614078322860752020793,421298786673733920219952502509332978249136618093470335804401657146,297430878387744801109091643,272040630973543352835122492,309522645521233511772431677,459410703171527889005487424,421299188310153293346186574315507255803934870978543453851631363393,259946208121428378947200324,279289021235282238562313541,2387020430027686887190457427271,421299188530832651230874569919109227713579393419641887446070076748,302264662988605082016064845,1990820379943702200594899445074,454574999820965605759788371,305891440501511969968039252,421300192769030595561376622048676813596244995996799856641354114389,3451292824266721499871771673475043653316054746155456451990598360376665,3050430545678742395942117090650,421296175129671830619383905485090773776070545786615318522250011995,2990941722028486155076035454300,4090256657200985375872209495391,10304702164990592434862950156379488,10385831803403871311271209145771361,10385792185693475230774514389132642,20608176124192823071773857920722275,421295773395136810032923692089791254961393526075187775166888682852,10385831800987052239343518724793701,15091123008167146522075523541247334,9087618921352024811390322480588135,3451282950636873894732113134736679685064350825084592054653234753971560,85080409565416877166995646704291882345,84416120006802767036113277992681088362,59819560017913150879960194246011725165,85080409288071160260177547784528471406,169496854308714830139764693340192056687,14317775398827192630992840816747663542198674800,1248192555934793988723529972610682611881254232887862641,2476152119350389041610709869938,1842276036823921285408309912951,2416735833167915199338140575096,217632031421548735164196220,307104351141907755173979519,304676758396687728357287296,307103760846097396468327809,461847149182795861154801027,421295170842443002966958853776911733441713017195235070064389924228,253902993706008952314042989545632245126,3451243455915316515749436003599220884311513552082509315418713388098952,2228539926482874049795155600777,299849025319003235060819338,139587679539010991618061380283449617961382667724171,309521759915322405422933388,1263261083739698764995389952987931854808462,19797890041790804217986280237180305,14929596692195906993150097472234899,122303824079266041312295784276396483988,25962752021863695295038106232694165,299839283726515924628972951,290167876593017188352828826,379621450422038109479052701,232141209256012496925926814,4169562199379942833079845463455,290170534041230249865815457,2436488466673623688094765655458,35130401162714250326662263813973411,17201266186720526109506817352967588,2436487257009934310518014191014,1822460533715320677875035841961,299841940598147285410948522,421296577084871231622109548422368562188641971741129651959018956204,296213834703536110908843438,295010370147117765495498159,1897358345350612743614195094498575799237063419521016588431682319127128151736853938,51428246193612115248904580973888066149566917770503885816210869,2535607095586795531661597353398,51427731233203286361421862292714484749956375601253005451994551,421294367128122803306236386639811487604080024333846004472873362873,37340209683300512245179,2505855422014891020492617426364,85080896392779479686604555134277330367,1842265156787323341012868408768,37783489987422799668675,36601583168240442189254,2535609513438380704520614159815,2505855422014873001692840207816,421294366515112613607583161840334435510975759471727824341327816138,2535573241530982873046192793035,309522645611292308568745420,232140323776226381211772366,296220033944594922343081426,2535592586705766480249178596819,309522350283243135798519252,309522645737445878182716886,37272306354354142867972021413906551431710042629592,383169560621908991149091840032848311675872798493058522,25962752096817538851017276697388507,2337458098201054065291651294684,3050424501787622185336264336862,421299991901775067937472500628849755112900224080771460701261014496,36601799402618561013219,32322569069099636368868,2337458098201018029895682926053,231611788709081510970988995765768772460938385672106389026267001487291768514025,3451243450491802530673321261801464213333269427702154171878364291671532,691534197289219502148406094799458301421037,2047303563141056075351601885639641086567920,22433835009961551177202,308312981777786339131893235,308310915688318925056419317,291385954105731089848116728,2832519253416520878227651765754,309522645665377289028511227,5709671387402847277358333035455413774404756990,51428123576009914973332816574724566069708633981241508790412799]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 699358460805183750424831483567032429365459105907846765217750387349176430303054498772235076649454470556693452794407216036384090144050440956865898540656293082295718077094389889425473146071131751567257754802485085701783633380511177602562368011358583838963720442979063460989133206889696604757765292787849347870144740355365270196804298004319118202533863430481476789895945871090896711685881372462125318315672498096856625529298113760495516551544047174149395603673855863386225376828584259532740946908962065728806784844787891817266691307889509552955568671182783823395329685943482579100980322486548700776671873114197134913292050312220375737411255027121183278153752174913949128187147901876927912379826013909871074879535960215126782463363349337001081437306663846527795108210154446019392877528614845359178903438540073336811332419402302805617342629319789534108144148279939769797898903763139414980042811381288913495028595361060878976445601589204959569117955687008159904016626607007593298831309831729520947748812610981478390539346933451193684819865527703569503565444589800952198816299412428125539739975422393287297845621299696339356013546325955666153514156199261657812230668329066090549178601669457342187201899699687286721617144452058999790106306549979228940931667482942558784249437419419762418123109259226080442321289323912440464549426059068837925125835221039901610738905760310607129184023157564823790150133489690852378180037027992336792862942972924673612754379088209878990330437779772067049200693047137107861593106164937310903681859669235970242296042028216380935447447877270292384173040282978436640685199920978223178550916709831198523596412483219726406188268284443584900792750847592744790296762901418528104287578795498751584459011124647578748927260602669949174138955355796787683096853311350467823803209774649396586442491595142156264780152158647864301229318558479909211582176462466013660592720336165314929725194699709866864512346797452953149742951293935239730747492867238768867381687426366065188822034045839737403017599905283173259348751289895091466326925861610930188979219824452010875396296773638961062638439788297987034874538960258840445672934099681808301208365278426181389189833070775716782521629862480307908619103472142432402088491524348964401510100713474174670524293629506416139322534932724044661522130180819883825497364506136729527384234402308296462182083594442559847391540174740032568968588739573154019129119250477362831199407679869266303299331412483995552438874516902598962927340514035077756233432760861845527894929872461484240755030143132083521069202458284461279944032457292984966620066628964558930662403588304157810288174905782846103694395005716097077141938394763748380881058305550555421036871161606459663223856485425012054817660573917093677919191333115581881978804978077747366467481087351390143614250564718989795764644787421141918427214508405939995278203583733129957269486212558801709806090882183675630107351417121660290826395128124571739828814948191107505810120089770455793717757804642349833694287926329186276069951486146460885567461735188161243231617881851232887216805738363065136731507497857145456805897312276805816458567990040105038540532025775307663563356057813381019858532198869437843350787115431105678836873729529886041938917413383902734617695159114527135144593114219231027927501996698250590348039767838612521281716332454577958257183664451442802841426374445291924263370597721568290996733007865245210403168026049884903039314599935077114797636109085679214242326694217462871527294269982650033314138262854828540299505802296258858570892158658346835484723538015353236584087595316499005906504045220891484031382979620)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [421299188653489168836362410674838886280869282262850965219063506433,3451282949230631439558848422789284937533453583217329815959577969436170,309521760077484977357628939,2535609513438380717723344643596,2535592584787088904016773522957,109672425284300692101137159970668291600,421299188334673214326978783209382010044376801009087968049985103377,297422760703314519340656147,2466199027616472814692344636948,1822452069906255648387078727190,18498547963760391418614599689315864,494463942418609938515961369,1355845140529606680952472286009100484781596,279289021235262444668560926,74445774203719413442108641271005521441,276871759909884336914474533,301050276284162521898821158,309521760077504764539872852,10385851610444942238925406371915409,227304768089831635495462562,309522645521213707139393353,309522350535444721643169635,2535602259293131190792571594596,51428123599955156684303290659088236723284323852974390032869223,766329988464554141696832015145764681508302146899388264,309522350427345129734842218,139590177919436654624849254991234444822585609561964,421299991999890702975915957692706392262867252576836772206906582895,231611788709081512778818836447374098502707195841064650375211419069149802276720,2387020430027470696815352227697,2387020430027758953580588377970,2179039251643550627919248893811,2179001772729515266772325410676,2387032521352044518913269245814,51428197138789032067657668540108000954238141486102241871275896,2693850619857224027070871644026,309521759915375181712631676,224886916450593578097125246,17850382531872038398223483368843137,2505855422015125207673240856450,291385953727318742602655620,1881861102090981854325932238725,3451258266662173505835736531534212684384341155445795518986855234938762,256319723558434733344597899,301050571432061099081246604,17850679645947489401656219202365327,231609027349945109145811744984715444356640508845270384647666360227281487669136,3109815400085126236027799545745,2436534410725430145571917637522,295010370147117773816506260,3451282952444850848994215445453961764975543329062784822037519168579482,1897341154259363088280416416242966386756027558681247985714201545093105633284204445,257529536695491077269890975,28042221911050895468449,3050483746679072905235707635618,421299992171521224086969553232502999602938886165960566095958386596,421299590069184288209111329761031943467679840925983617706383255463,284124281611710407660218281,1897341152050750334122489814914788920169577296976290661583360955479466941840762794,5298050814461615832265676047761195102375137600779420592292397146318763,5405890601130218391444344108109273625069686178469582882216811587315629,5500250414465245630725678660913842332427416258909255192398254843373486,5338490734462341791957676570391724548385593392374011757511633181878191,5405890601130218391444344108109273625069686253430363188714392207501232,5459810494464519671033678138283312886416960542275444333676599427999665,5244130921127314552676342017587155841027863386895119753827770546005938,5298050814461615832265676047761195102375137675740200898789977766504371,5513730387798820950623012168457352147764234756159745172141226028312500,5351970707795917111855010077935234363722411889624501737254604366817205,159656301906259111878614833091693271623086300615690607279641458229674240805950512364201910,1699015332672295973073154284861751888058204906227597214954968031259207820082886946446970660791,43401632272069556897920418183259710278658182584403582562206948024306804664,1897341152050750334122489814914788920169599077706229632828935614394125492338960313,45168479336847941227503715684002628794484611686977007876105229994576521146,24832019504032173014478671073656337266278310447995459837284459053162699412782169925564,1043074329268855810216597326483470264396259921160845484997077447666042791545612382202683860925,28272586346428846331275847776454522016191874607374586525488810833812400062,1897341152050750334122489814914788920169599085682571262275718066041534261395400639,102809328929706930912304899039826756760006303802859813823935622883480092351369116747490936314174580675,1043074329268855810216597326483470264567938336410680741240019030140245094408450104448772155332,1043074329268855810216597326483470264175550627337986236040471453750744945346207052678876506053,2337514919485481402737951385542,302264220284781502168410055,15543018717599746737131436563781950839510254507845552927919337687043579295574228412361,56377825827973983315914,231610242623521911579653968678003844755475777708580909660377439288079225857995,231610242502147846713061266745103530924657958238691250457241760783925484333005,290168910709783553533028303,28272707720491302418825691995982513274273608183474640301340959596991752144,37634654943360616015825,308303093241988962637883347,3451243450491802530673321395616824440258468373998812958022558095779799,15543018717599746737131436563781950837318314267723836744984670392605177733064354310104,2525685431496448285460955178970,19959772940112653673016272932677597,2525695102903041231291102734302,2337458098201018027693438052319,85080896392745624008163101531878467555,2109703727635435256167126378469,3451261557670650582210142414916703243203519759781580678744071923443688,4120019211990746222419983149033,2436557382677474330519436306410,2139382853850607218198875580395,2228553225847157128277437032428,2047298245255517274712830180133924450871280,28272734680437969569465486662997627523805363186646195328140492779877181425,162181069700058930071718311685028390898,7700179565895803602597160531975787409164541011238652618740,19960198792695831695346800077252597,1822460534305670535827316451318,2466271563903627561578576095223,2466271563903627561579650000888,2386991416988733892787251750906,3761333854434029363969656187801076153977820368694607960869491362113531,1822468994720084232015351916541,28272586346428846331275847776454522016190981567258805143449280222857406463]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 30852844997853782161743696919557400960498305431198445271246141542517605248496178441313238086184826261302729706987605443372464464484857322061659649980085782126595416600671844162186106275965184282851276850151890350656640291074447815528348566426992386601283501627680645205271792450606703767243250881120544679644014203555260981394597025462640226319543224292657099692436139924180286865835036941775037153896032501705392041250054327837016081039506127320918902483682120377667315526195327068918006140822400174370267177600486696424249666725434319380643694020460462873214296396419969973833213470635697187732905167110162840438600916564759839827509402984247871197708015089449307986325356136294257052254012015687547797374769235943204776090579255033069689005126784770802332782512243862423292618747152818913954642185500835975433619671219061731829337646490907408849422014005000811762765210683650040015162272260312766333966576266851105353903892720426350544149273481078858049858857825281872115243912137108025951352816203605838162543004367258462359963544197567549929004961252410639754434592327502675647640467007311937287964942442165745948173908852153793770156700004310962338755048930587532242884876052525008618691910967680571278219216004322054354083033178323047697061075669938488552928744776313404515269878645998068623839077933945012692227702466879813207712776677747893642973328216764585185826635946796577780353970531729185030583951880206100034235357176020003580545874390773705777614144552031264593787536793157114212255832089133032589896089077669310840060893246702016183884295696109592195785775130948678783299356695051701185423262719070968296217118574558631704538822012144120964819975617189575047850952008285039482014797174283553848688998299115165244920098602094422981908985060593828718584484285825046462000929056770640810712003746980150276741725772791753060244649851046887711680327197428330798558901929798219398360970675520298988219085709410058661745302241293356176724851736156898762052269385289003872118326737482842826804036773723871263977213337665228466301595035732814697596744009847926891699088773809859230248289712947473731493144643905978728859528444145100763843869357551338009380567613778397166683449879335186965338807070071873212707473853894869508279403242103409247647116221962997353049055726083947483023293743259589812728833006234102375616628723346035254198453075415833127460414785827019029837308022330423906360945770935970478312847726648243349681185428326342949753489168054521211762641574065246965550323295910968583581091113861802106197309507767292230741204763360546747282042343039362147559152393878217427212671665489749999280752701929065861552706285958119561416994448259679349834399448353022108954412384628422651302745580445142046632222050645709453887104906938380137780233657939952928703254363560372282836800826265622436080788700959413900750692887522603484793766188001868992842547719787570473066178357085335740592258030095537364783207023200467290484349251726943035734341341687171979484790846858124996885853205381107440647843043423132495847633595647554490393679710745276741881798532858613546755847166805032601326948380231039035322801096617362972835194197082519392795124939593615125285622259007644417553144943756669374068345188375363207628050291742751580766017606214361673971967313418152827284582875473966944355285)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4040782583748739252703300102145,309522645683327902709426182,28272653800597968166591947376850406234741766708564481699090221800258676744,16815458862395420647613830927671497452791638028,421294366515112613607583183620400085002892206322622136335839143950,1822468996195931855299094816783,421297581200436601396983676796479956794629315508162870712213055505,1682441102953482770619957652218176937109529,3549170796561999898,2515698492201018331530660882459,573440552435713705614118372688123532393547262420267416184787418849710268414360324866913388403981306964009,2129479336930903436314551298091,28272802098411816833566913888779019906199735886550452191236952286809172014,2535592584787124941610959251503,27156904261108635740209,51428270743479266240311490765088954865365203734901500071520310,11419310155558386279198849672664795923077015615,85858135812638588498418006779665191178518035191100244233203441243829689641411154634775598256433014849,5575817906910601542046142820508365289637423184,1897341152050750334122489814914788920169599081695130703457549374645019792781486162,2238410805652417506825185896531,302264663042668083249227865,51427657673417325735409738831297747574542054143241978882959450,2416677798529620899475105622109,227305210955793597484279902,3451243450491802530673686949432118754395293445112092282575425935648865,162181394238419629127101290821112047716,1881881656486588758395619584106,2535573241531253212182023940203,1897341152050750334122489814914788920169479267737746217209778001421272092938217581,85859871428417916680248048672924906043133689853620054568344076243817198095988253812691559427592104058,162181069700058930071880480860743215229,3451274721707109151858479699309769712091366911230302754271536770066562,301050276284162520556808324,2535573241531181147991721814149,304674839881480786272725126,1897341152050750334122489814914788920169599077706229632828935614322089894171191431,15543018717599746737131436563781950838779503661959505876006418462469242775040462235785,297428959638095574791596170,37635645818847963883664,2228560484125450226187356776663,1043086267940807184530223084317095787217749181109052022346223624294430352777629747760715278562,1043074329268855810216597326483470264567938336410680741238689720985107575470668853767492020451,1897368295460137644036827075362757469919642076816727953291464620098379423197210979,1881890116605854540605524748644,163514516476654276642881347005000984935,149552430075489230586845091156342253933,1388511579651107705839993499528562818427254,421299188310168263507457754754098416147676383865513789568669067641,13918333605251448611415279901587471466972814591819766280258114303815519681279187097375830465259920,10280480684698648627336258558267453021790083452181092031442059065493301710809033660617973160946078,8544864905370466797294365298552588407340550878827119315109224803524300314742683749286380931590574,355546171572793810107764065757263546602767831731463868584162946045945752496559,421300393930525267031352987420688104866807843667766549220632701365,304685908125993219816991159,304685907621590061551495609,51428270743472322635663206472333164897644767529832480387770814,163510622254010374931683968393425201599,3451292825271327505720260257633033397658628793324482647699933784975822,156867727846851209610860233000726571472,28272909954657347756978341825114356243808488049225384587390547059889547729,30992789678531565876407684022774226,1897341152050750334122489814914788920169599081695292962736796439647640629141252564,227305063381841007807867349,3451243450491851576518036115228857267978925118169132054042386915273176,28272909920091306097669996713493732921233166261436495834528792284556044761,28272680768778787311760601634281313222517601430076969049720706028736489947,28272909928325458092198856303909552889378327345804560644586795409423608284,3451261558474928836816291048865025744179359019497431873887941642562013,28272734691963934466489806292580080881482981459177086798915902527015102945,36749301304219057400290,307092691520710050530142692,307092691520710045159008741,28272734680437969569465486663220645864826410917802944281703540809098734054,1154361417185223450934913051926067613051367,421299188138415009507896780946786193889871997029619810794961512938,127328409334577125270580728330501741280266641537205089281986406171685205883850229295557099,1372143465705225389869816868678917529676278,10883787349875775530179337414338366026150750711,299841054757941240663943673,307103759260823717947419131,67798417171256920748978227516539087357,3451243450491851576518036159841238030577574398869048656652688690653694,224886768011729934822812159]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 23288507116787077669987765139158150075981856266653188600973422447511812584952914862926471884224440279970726990280525197148961574049998146586362517853411905114334445378063792223021175952003716767708667551929734729642161405263696795089760606656380672493495625407791459791094445666547208670667180188693438007129938114341795270639286143428501777953482131498322688369234044483626003897902898334965183823420494930528883935850418569178136221260481387066589568546723578572198866965223721140955758770342852673095027179368588886969338973544729666188758472914719931197485448740304842433355068517844248395174961870948700469157397122916139361599290820115688080299485207786253814776151861345940139156813849542146340845680701873071749039559181830822906272689569852929396059237318340790348341810736785611109238534949014183310495125108382623349270673712731532645625056088712622978980083280112205063563105344307360334964502389889478874350584830073918107674688121860976742264834844797789731174954673714937058435216833070696504818936703147314287759830000422259983477382517618052965036143866434283277398914367863087977563691319541731228769252272478031681799089596024430091502881483610000102044601016863569817636171895311173712845242554365309110251619999035095093443321473165468283639438171346898476805747950021474070600491624007910644964593682841945928648479668345739764711798749285863568755134640190049360094142810385823742307531958519900897215453575755492402066124765153509414299055997284984930412385348781562107646636420313249653548922167752647077286746474761405089888426519563043169106567552431644787562096472211574416848277994064251694472983498222550225785159079192972904517045800118755182961112905671842144326747092061711252960070290203526896702972865751665651254628101402168030548837715879023479559839695098482094639214470358632054226895307284396331361156639887871987888793181048140968714680756586443384156689340962264606940660416602133922827500654380631241373315142993282338798671270778454023275491715678294162964182047985256162634601717421267042758079863671486573382229747973999061686696393435286450276721449120640706617710325345413922536142190251468364997744999253464023239313845233981214687696889558336674575167489736793175004242114053667608658253125435394162266151100235120456088733510925034701313169394114133047099563515567577717911797924680124451333747519537217443074741396954455074169308248193374717427099129647790625144714640713384085135816830384312977413481521108631231955345646968095089847797413086169265862468109774600354836382574127189407488835024069470785811912317237874516042673800700219902455779251137964432422482543782430415899725898952467518200556234076503496830828405969230976468672274805006434025086648605435337837645713839646044648067284563781142594909300697903835435585733850629707814743056035114232799952540569071638425788861062977257368058654700010241534036778584270889431509725484408494940106962332411583012321772914111752900099070900605461972259502314981967809121460343726825753643050035707255978891454853506467172435213477337639122045807867916501004400732326293803350685221346569344572550897496670736347764879834530820258026116254)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [27451998048306876819968,301050276284162521898297857,939963325915015088207661197750950611470280885160520194,69999533304794864003435440525742804232934194631969482112517194822457801663623757911763566165028448849,1043074329268855810216597326483470264567938336410680741240019030140245094408378038056493722289,421299188506312714903958335346182059059909521511043998825674320606,421297380602933208924481463703228783579289975155003698535021685486,2456268906358843221427883911922,28272869506506006957322027030045663375132571982955731489026230135219956470,421298786796354515576696387002236189645894693441735460931088296699,231610242502147846713061266743276564675013535387314439858866634720120539589373,231610794709309759079950531778996509217548176445478481187927031874757483440895,231612340943157294872229332882979035412146730760488579721289658653971825699594,1897361963853253069147531209457305211786821293542059648362334091976863119782062867,18094048757777163173572500498164508,28272586346428846331275849238268435147323102668831006387304270995817638759,28272653800597968117546103027639997116794974682670052272311921291191266161,2456285834419785168382322322290,3451261557670650582210142414916701913650906385999119496258162911357842,27451998048306876820374,37487135018548069378968,4107678717906168731,204718312676459493344592554709279189918,15543233657570460941216803527316984930009003256013128699316456773455945353882143304609,307094609675629017053277091,51428123599955156684303290659169386174785221432719210681084839,231611126141432219679467162647690282541346803498819290112647307734820993772461,31436548886215157984175,51428270743478170114083492587900302101739780898777234968816572,2297893588806168727228369775549,207399332601598629525531528913788072272730091092235988153682621003321267099948590240574398,421299188408233000288541448410582667387217812633371704176961399754,3451282951440244738363731545379493211398387224092605651026981160233943,1862084288445315304944275401695,207399332772074437972606195238100349063484066199658572979967427035133569405344845619538913,3783299521305122723869572934627,139218781199998666204364634943507388860629688003562,3451261557670650582210142414943926497171192731736062430300648406133739,7009773984488250698660702257776111951865680578539421900776891503041255903445536610251095690207846687566670835,9342799266095615306482237658716816025601427816298827131900,28272802095120807915161754536167516402099020201725609533078739527077866494,3451269787002051747456268864278261279553103051968458176937092183370751]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 145266657693931439475530695384562776369257961683660159087874096978203957676766036019291493786945792177202869981121720498646416213162734297555037573666668553023486166074742504993751083745280241516281391679987424525480824551843495297719476044750922856655311304295386070842777379407849167969319494780618800788068029437301770301399382740020523525141141812278598546715656336803549936871782733741052857734317748500925797064018496306870780318242270628002150091895754695167975514897801345750781875324926755861397911477885820327666537660468145280265809497798736619999932799706123759163111270904409123173621497627897700307868976269821287612198717328601350343234981084428911871843155293114252452287658454719073857626888469894053876809920505943044086415478167014076633942138393631652351675439977028805181773102192802320524656899460742217041998467877389685063837552693861887599338222463063842991931888582456857943109303445367719213317015365296661938722976399776312767744710646438019684597901696844548586743803082618539687751060973090076772192719057944480021367060839989123679554778335925580135799521819623321050314407850619079136846246877716035010057220267552288550857999523836007558651789076054861539535886779405944263342026356500570937398995055521925087294992130659809184918121297162906672910797312361958301385747884758507464601357587303193058990356133602460766374965836450629008034124301803149762157632869501938409386931772883724143206938012249272179267772267402920904540376647849423477368967775345547211082966022215537067929280120125525572085293952126199538417070265823530905120091735886197220732141218480172186895766138601469160102915690039911408516015714358715829066515677185006093685785798359962725567478292532822884090282263475372298643356228879948973415972402451114470836246290492763412378264084828915336724531637253339621906438342241564457158441623880776030703633318152702760230835444897423498590698938843839803584447888604798316150307004239552540495200783752118656555524358318857161920467108381208353500395706084357762523467879250046659233128884314848029878956647074704165444423155880621204979231891416967481550762705456960678012029131531927969887166345923610492376889277147967212386721311663740822438376261724196945337284287065667260098078419447654897294586054828747755182327571796230333058103186910759837816234868835693217169637924622472167892376500944297942375820603257149826871322320219775592487495542536685392269727416666635151860128112167125544133560482338970427054612074817933653384741624634902985178714475994898647941577606099213235130953565332450412016264444776010958643522738220334876744675319912685792757739705022928881189394017352770087089947204759484992071082559819119570074144976704366064805439179636304637448795365421529523414088997493704760718993901612920353084418932052268522325168459003161094562833381682796292975838812098608356046811184604439623781455602861632364716313329622537848204957561677780176968976509437736)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421300393857013383613009316969243830438301540986514214710177836034,249905167870109046894199469206602001411,696981373615767788967370575634326090689541,3451261557670650582210142414943926497252361996321479660225902555704337,719028061772379946452942407502996356081281138806880910400510474266585566212127937123043641172651064372245,10280480684698648627336258558267453021789911785738828181712298349673616016016047004087070924942358,127328409334577125270580728330501741271281694132642088841289074905306684463976339105590298,10280480684698648627336258558267453021790009853479725880890621798872802004219465803390046949288989,1043074329268855810216597326483470264567938336410680741238689720985107575323040849184046656542,224885735786915266647895073,51427534974989332715769428935587699647335907976434275042339879,102811064545486259094134940933086471624620753335421191886681883672022576420105801219061519205150174265,421295371660586834265762508639308732791058564530833026678166793274,51427534974989332715769428935263082048802341584564528115756104,1350403941834163085932772420402804402433102,8544954559325178391125242862363211268281857928105503521348570112986126024158174959342911392328811,1897351106577595160273397897160921617817710878569403936715709037135068183374081238,38482650403757662833090926624011547372528380565854803879546032929702004076100086507911165506595986544415707278569,8544983080315463255979383831379760239506698799154768008664661748932767399572564083489106965048621,573436177500391771924066855333428613154893164676483183114623483284961841219647834573938711293280268365112,1043088754314155621935217727363403783091636405380799000288241711370331073650805604640686878071,8544983080315463255979383831379760239506698799154768008664669724300821394050567306447963999710630,573436176832879525916143128786885052276196922425093997465740859996466006318382590600608585514884771556782,573436176832879525916143128786885052370558381666511175683302076578868036174228156443682250010326089280944,573444107485961465974809441279570375094268258708668852779556875538379075915105006773577238785541465222599,11630828271476883076725116649818667896406126350239529136222604367361426344367813598341513777500836073443939127316594567284832179208367593,85114549920760405020082235379549587744769146654062352490881015612048285997029319241264455352403400990924989374588181044643564532127552450958160329649663]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2333663584114226951100591524791524678315632844273540114490021375217187730805063389816513691358726341726711239811027446534673257967836975459162357661346694969323207535982423903296084882834568042187322272115287394004957867373757989994266828280598549417791271045030147611081414308433272569680408629139495764318072357912537423764942806957724619990446517952641402978859526547852607107127965729620357993815263732818327180455623590391907915671927255571632827995934406362816778143249360344181023179804965637785984755527512818941788131811728152213936913094744474896896244521282266675975351558059419287688192470723061087094123340427496263427553282313305266365953679456605740840557186288006822369977794632274148751810518409802321675824189402801925122062838530897045164358011323170036338860691249706129874013441684501903375332496872039875819510632586130132721663712371106533575510071871720201698850097119658917914630717445547253895186518253664008319191387752645188115247103460483347344046476388228927290735428162186694301568762577931595025393802351812405251492866932821142687547860629168834150178605962034122662526781638222595166732036166022354911997727287031526786767795404965548483581020839003223754558635846522947320093458944905784618500784515145946509736136066385152744359313880184153272375926199912965650794258025580973866216515755167191937388785003863245422958645780037178081688804229618404504499122772025952449331084090854944697602594568502338868691439483968933562825522792756755167461001702264548889095334345671521248370694590131740904064827453593794269212208490790750867620288745830186429908166802125864712139523231511210899012074745723008395815355239681642772734707399747754423225215573483161186599035024575411331237934336925816775136278498236818655216586190007727396296195263228349044330810355643929892232745202271145456171092752751042727728512499330287155586346730617979606979948783725907624728242382880058951057709691354127613568799542155870537848606357191357437365418839959406593854288215590782087018589100759050505572432590172174788685673842167584182631813664362224813168503858280277577131708835133533290358877853566094718824164683050413382608283770270040457964094807462412317356455116687553945118130723664593939256126920866446203118940955487499901800668426891867836509345095359694416380066078486080473823261537259920416859144685629438198503760445247730084526822297636143191104348986391396371399003985593055184676870661968893648295491696650703963886104782434405559333410753554331422638475525647751423515416969802999264072249586170691675776880946337896107459236919461881166546224203084096042833563262516491991570383541582546197768610807868411683864136376763614247606766600717856650264906705285110465856426415366424865648128924125115685714707018529049985120753005373022836419771833818388816008317621509001467488245197188266008114644580)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [231610242502147846713061266743276564675013534981616691493616825822151877865193,297422760919513692418060011,19554471362787696783898525771017972,69999533304794864003435440525742804232934194631972478557765751971683706195029317670288669748205924106,573444106718141477013727566140490698598072335504636543424005141063703794355459540957913843253788453646113,1043074329268855810216597326483470264567944327473230340447509038165144379968040775650156425005,573436176832879525916143128786885052491878141668689057755748893027595630169882628490765539996222396084032,15543233676572459909911019770115236023242094719989543405915395377332175123799380078503,20609364644566664255074767751229352,15543233676572459909911019770115236023242094719989543405895572613731888170328937738156,1383029177808857921512410269745596466147251,160191122354867158310196391759728619445,1932502819076719338278164135913393666161461077489439450683521802452247033486884415038030878020227853736348436746941338546684737595033632276309175308952844783544772715556863]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 21064556214543977698304896276499277511574197720237761773752057223117300379903280703917831903921183234470559107230463806963053895980083269400331464957897983918387684961735637172913872223618398116977660046652965914422905990507295511197455296629321897822527140394894400828086709190867313422665696703545467569307875591776956978760809962120803327291718592930076866844573577998238030122105622247215803026829948627050461767720498013685900713040087751504121475834848104463796098593769099381474660018816539944445067079649543804140013458233513261335125053907277786231577260015929152689851618617540798835692996403033016267244752106136642393356450800384212296330468348181356342157558812993042747607243753954791488167033713058127186159190307686331606221072964020242934668603680037615101864446270541946486005359829738434557820879381428403051076228084108470862628914113405033527479387012654241967924817835797549247532996177480558717452536500544332458455599928163178954129173412952310842298959814450469265062113336151919614623261135678381756055988178436265456939681912947798591133652713469011616388308839587925855316124354569815184070367629079719326358090669398394597564739195872203786382216955164925827333678862285690741557882654216137244909520535728886919731381500676645236967201766330550197147365339345797752268103930042677288819799978452658802664994262111191929382310539715297172951941148148364982969558639531775460658607250225805759294437405819874277162105473704727941499030454086814777456818110472682573352213858548948228073421036450476770902156809296910694311373208721061775305099729973128426798018384590762992860462632942942705349823420808787935586374292306372755245014554414065564883621037174562575891613359101247935362995216641726348995321735358198097530142187801453423317866083587067441356233898369175688400855373139172025911717389368450048368964251124684125209966688123974333658967770103621979230184503617066636678743619449010129149627890573879318345966715709942826537254719965535745392627561375431672365218987985176784362813575419421456890644236525167804461103547309475894309012663999055631401222214948372122165045944442642763397486725071795313783316562095216182451162791911466602181464755423437563627621553172066667023255767082523458210990243946142577063889883461161388070422220812617192195199872047398528475295877243497256809711394900085465042351064554551576594935036279297691841581954756578229504634314466880333129739926443377990913807358859725736903288752397165571013617242737011078992917550794603344948537349588270766764527852310423961201705074901414260276500350193900615813008342609723760641740467444620186357816165887849628754557633080933895873530620609856435884532994471431140128356569790280616441831217926517625514826421818695099922860354218957675181977228482087817615471916048121507576)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [12550178777525178112077019156870907180739838053640282212707936743829366580220732555841850872901857,20690553704102271011159837964644582,1279385921547391839301854473049419986881584453449879198865049751720792122118867289561249231085,421296576864093088648699025258386464068714158447158141629586747752,37783526016212301492586,30830500685095894815801069962932589,2535592584787088897419703759214,2337507665930563710560560656752,1862083079224041540361086677363,8544864905370466797294365298552588407340550881823563403858831688061375407590735372709740723515779,1043088755285490068048082262823134736380748308868866139785327165028158484725940329264616092060,127329077371565339278728510280343258597692258714553543783639605327680365672951766991516087,15543233667524987786046245846321965278316621513049685550678210702600460731131683418615,421294366711284016190714611717170359532037236658859747154565935608,3451243450491802530673686949432118754070764987933351308726078298010111]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 786476863542321143324248040941523512531160560810964557859997980798871494052963865415942055953574335557808096902597095013258937097400558092272276919809834772581003869488804641570018601284049348196954399835182027491367604451920220473177287855257721431123586808154137656094501046404590444026618289561213141657272961764568144336547613118969540833002415094417198834553610289660116961529481436738885493250602647291611987448987807104702230729269487863154653920088972278567719835915861369719385367968368602454521489377345374293303792669221525320719770062601904281857230131219692752247156338632229245911085644057833060628270232153649302488695858880770363083054820252413474921042102389403901298259850622767045247944259952242392760798287706884845192020863697345728796756973989023655609451900092326386769388690355921771441841439372441195912732753545995919042097858179907364611859513596741958689535300183179124863723494749976082708537236716190094751595074367945287266864266094280262619899126230427805455457534724664382907520884690684431175044700787057220057034005736856936742207179740462018934253043457511274602483775574176758036870017932525911128726741052048100126945829364311632346120175371580963669355883530540894668515942140474175099494865693633755403790998375366114605940099509497452379985723755740354784119490994878298423205882928575039720035967389771891168410684840765121149630167148884955558443367858669127344346878173721276897154896778184582269179719926809157571965220184570506230775929452235315250072913135665277226647620692691727135177659911048787298887444349630994183578917334274810197810630628666997548409095392669986440215306967623809927169988058222794301001150097040010107890774543855026831349001744761808754631784780508726410545081737681948226148224015062239644039554227064179388900911158075046536739449074852091461852597430751861405688806838260625902500808573805338263760392121616315311463484667648092022198563455445567296798206237586881591415404818007441214324016274578030177142718460020123414272024073579871022687300702265376967686826203639410534734958065190898712225565748121201031878255859818176381144376237317726261994222193457399475397967610283569930981156087603666070891763908286076117150492434658863033108462142232479701799421024844541144417849866770150286244638495864259956472114163912519188380858977387432854588400952402086300421356351738022028164138502298631771011950953259328492060509399532021263659809113034687806740185050612520915575166578483554599770594206996046313155946733970261858628622452544242805141295844632898382227238863369722083499279324814627701808707736956537636162285268439892899764019387469597939265054392719191014586357848353145843450341577996584681923519336303982248372284778769666249300134752473393770222075755239617297940866728450707642416310985939102478561243494884103196153208651043359611035061996620036)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51427804792980113360436892731736628914637958794819103448379971,2337507665930563714962903118404,127328409334577125270580728330501741277268004928270764268440684679828226255430375109177925,421300393734365837800608427422643959324648249675170958416683610702,692151124866246295926253100136175024743821392840138675766210532207628472670021083949492627222922619990639,309522645521220304209162864,1862055270683437321935680582257,25317301342968582705753360463108895541104747447782713397666334362325895077400676610674,421299188310168263507457754754098334948704862807154007310935143028,2535607091896654002009060323957,2535607094258197531414072570486,2535607092487310100337955615351,2535607093372753815876014092920,51428221631776728821265869689492723774939311094899510332502649,35126762546024131375738,31731696813386354176635,51428221631776728821265869689492723774939311094804939447612028,305885979562621037255635581,309522350517430324744303230,499298908349729660140630655,309522350535418326652203648,301049538270257989645087361,2535609513881066546688106082946,221258367852090647583961731,259946060457416992473526916,2387032521056896613733916357253,295004613916182279050867334,51427706713273536380972130381973397581384457767308937582228103,10304702149267915897954249730962056,3031252380863302369931478402545939607699989065699471957276951616939572191698301577,10385831787685474004658636735689354,7302192384999163925776390898791051,8276074915343750101992632363332236,51428123596962001331049601482607040659815848336721524674671245,15543018717599746737131436563781950839876209741989981252521643341936568432717348418191,165508440006055502898292060618570379920,127328409334577125270580728330501741280265910652630975899976964108546809564925248470725266,127328409334577125270580728330501741280265910206381926420900750608019102947206861429093011,1532004245303366468759401752547718161711406012407261012293449309549483224681717145914803696276,1257893376467573485131124585141,6277847119135150962439366535533232021885293439077880050358,6277775268790184629627597830458043693405772505655192990392,1257893375286981864413713478329,1257893372925798622978890543803,3451269785997715451833641525326000481842914305693003246732018841957053,153191099832931885530594863865784600701777812447602286373743085398730294170266485492232895,297428516934256595875508928,421299188604440332062594206139842337972447179544178509876248851140,309522645665370678268048071,3451243450491851576518036159841236701268458882685660813035926122279631,3451292825471924943261853397408314863052344844084151673255074848846646,1897361962085961158666718856952739534472905548111082594210750725760882011964453771,1715337483173470216523561864504562196206038167837195274850701949991377541660417449471309460364,28272990837787756016045601671190665977915705705082127696146165973703340943,2535573241088459290209806168977,149555918778698913789173364012107084690,2179001772729479231376625677301,15543233678380496152041347756359010906903804723464806106419101015538799214601933435895,3451258266662222587601603779644302125102365109622403530613693330371576,421297380676528926636199015633247309483415801367490980069026182137,28337441763843861492731,297428074212398826846368765,16771510773963787042883498251678155966453953535]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 140573821968972296655634503468194742054972235701451146791382484811326879491548286917454676888042033681666189541122235457585276439526135915014866122062489184763057355053046440950056281471605714504548812805712955170487397866115585865798787189400465736924020359408297191961386437272558713846472053608665595723561491649303389444341860999126613014747872086358025648946010090821799336835858233983409561377625336722912154130246876988027614925474495317224890074914128876227475808976824876270523147689428457640840492066170945885988089091323439523571201472609625432448090741682925824708091441655234255007527205364710347774755638466789345177608782617645258599283857797602340609895801491842698926464725285981763504677053629757054418131067462942330732519948601527554359120318753825666394825852131354662568322990171829907791599548973203236397050423606892689033322195460325655404940954369501436518457033989021309003415451461696811284776296972219899593954940415728923150415347962807983962289452542004533825891944730712663764479852223094723086237491878510692885704902968152039060174850867311295625690453786851368240209061869954360379930275393164509344812478727382229293720629189852236138570560115555656426856271123372779739249583417456681786040163165912407125189555787899829625835841780730043697806260208211155887494928683099106547345328347797881838649522363284565493714042357806113675789834814030893937063874141614134810971932083000313331184211543603633826469459148980770848577998265423798214157246343048518489422229186828729864922478721395809620610110744025753679828248267728218876938049541212055943025388845448649504994081532861337838179411707567125991778739660018464472495204819089728899818036371790121357390970642926252467153879847836409091045876698868285330967401523085181378786644921447721695121697710190570616972140074095952315884570497650102941154117999499593815411535841873250025279468477940234257630494395759281015957226021276434352545913226006473952316838241270761516720825921570479315740554350273355521282112447646550337977217313636380866018004512892509766056509590922312913905255169109736334805214522680175648218405520046922463423784279620618854868830871288326885021931143592473185948153427934061255893091940825362783998457826562608680350273977930106532564440687054560875822446668179172030354642002863801758996120176897144694712488532462745594299131844822303645317247264933054464080002420891234443502202125266263579955314178848082711958919684466931223112363641126814109954119950814933464963671482313906303238060083355223153448946846456682253426485864961244884069990039093588035886651252299215180138897159018923237317812517171908326421503269449480234934217387221008485840307377137333430413056210390385198906894584488389880883660331615397314717751944107683751872981813855481849685454257978882108838899562927320948578468645297460607842357600864296275709162415119832869469721453788122962434012474709666780156602414788786713051969521578127910089001181856220991367909330398893033773592808411682938535467380193987352892097854179471124242111859940737599371346105977079335376)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451282952444581096842256596299477187134546923264675346674234957378666,6277847119135150962439366535533225976223087625811724219499,10884005153190320713434165346983912170620531900,626962950462492773579693691499985039325782430664754841797974504668,421294366515112613607627801445680229898347642316326150203388605671,4468072241212077300,1897368297006250199785190608718743862826174933170152087801682459549039489587754275,2476177510334555939558418134347,2436538038388404773580211795278,3451243450491802530673321261796019695624803592633168411184326476313958,421300393930525267031352987421353286841505935604387769514739512680,264781763735840319162922348,1862080658273259230326254089581,20447046011898444968406301624448370,1267801731894731082500184094068,299849024472097779044857206,32321992601750800545197,421297581494708679452059187685711243368996440776280768919822022064,3451281303725338436682648274546892601856966178831426407281316880201208,231612230299509838184368958002517190289762857773633851502194507308507105342974,3451282952444581096842256596299477852316521615311687649775046916191743]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 25099076683406515155023587342988479001822378108020193217364173997786984432644773278690972104186587130463794165017780607413034443239939955108998993150296498137991875354801045218080420272040463228236913839605925873590547835656532908458109694528395147029115307033073490981003899125370514638597618826742979135021094936339326690891493868605399342196141310917341318611335934042172972149573338404599390664993710493568716903552177574118074492780547334109308410041620024789228462355387486784972026939344234111589937585044794990907388857386800910065915961813030905729814467869370857427197678850809574495265775386036018445138154314903930218484329223732261536006803898247321205154193768837683615788098218692502076244332169032451389110180764407641898308744219968440251855222332392623879026811808415040255675516608626028408075639144410899339725046030799065718043374714488560414686165494981326630077461661108917491723427526672783081438664280570400370980165786285103199788077099615426047706736727415340978456832567083378756392445826759839884512750701650856799002052544591983965548511253355675535504614853260449244420647133270964806116277066861931336456403852693690450407932731557013163335921156507364634614252840609033915894630505334251805715834431417494529379808214978994698576161629538650953559849182732848415358585656039758585966326894067233012262720690098514759981886878474423563113094847902427974633882229098206712746142652041947053882139264140117105821800633348681915337366357909316015603836753235765978143019639738689284154117829105119727349158210271612300726708769526791927482831232552836248075116071663903379485798999277140785789987433044606481042248013308040378646324320778551817100589818628094392342291532947457592137969316736614568980723609942526051034417631055042991075192541394327563583828765377077644189765088468900224284237703927820759618195320268462709190501927045661577079824499976602562886922777594424552392949060499764179801255609242046503394665104369309545101193121112798344406064533648288856572909431612495537372611179170779101215729760184375975047129511702559207134671173270485668116908425431703797848466566868136634329287391089015910506250746250825726945151132202021345842388955324883905248846261887004720737195378233432928683459113198966606507852401624522606130175273931930067343581696269658583341831045729377761426127274783784737584463638935814499374147095385433937855977254081913550386473499707183114304124219509114050654587208031694223430064357971128684756970392431530266829108596163440702628532924469176155292258479580033489349216113327207905456174865713012100570825956838620068076988773137475892155483944927792933843108931892296768977515449352610726331459976984472391439535308669598686058454704077225857803884232112418781673843991803013445995849302714635297360180268498145723163593777885020297124664097266515694506437289176362990126662621290173070857459479546599953730479254545743851020214956704057001489)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [307102579389785554093094420,14280490257818854273033555316979297,19797979183146072394007623774647906,232141209364057107346568838,307103759981399656179086999,290170533644843099149219496,110348280337824833009084591246181799307020939507371,3179097725453571856390997423796,290167730046105242083800757,51427534974989332715769428935587699640082352680444129147369218,309522350427358332196894472,6899533748278259175417064948726533124496533187164327001876759188398938348749110398523996883272501509065160458,276871759891869938404865852,3109852884902137712962876290894,51427534974989332715769428935587699640082353166832888903382879,2387025267501978925958868088672,28272990824622313192430123939089630360764587065762773217197638331804301227,1043074329268855810216597326483470264396259922257506990773704363553094658094487336162634708920,117296791770814914990277943786979668798572269746105,421294366515112613607583161840334435451554631238782185577691494333,3451287885743567721506816894445402896908537440094497835104269805828048,3451291176752682363918901204383768011609547405566229102263996503046142,15543241093599876234985907783160532800215229717863924535323159901981113003025303484415]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 112247214757588604921932910845141073504084545620258455936143439834585071923425434601011925878578926893998047702560796566271472665973635212736288440963042614725313970671613304547445210065826332893003695329878422384154616697088243967902838021937545739340412342196606706227159206331331318743972650312413688923259021922641320084249448315356533231942724854930919105545495000913386205789896137026333634717604986396276962905108958275205903166354498497297439057494790589854321572874459573965896196863354838798370214218461185344690105132014251575280189407587032741919044798764164982819594201792994205899311128011147626684102797151896071864791024485559667222146025021557197855998877257273160290976151558409323147939911098171874339294057445257878636079399285045465576177295922645565261537928118831302036189205224594577205958349755695555284394104249307290026747810405737502631240025587894841061869844893710533744852247799752281917429158989680989639195743268803313030309489175163556376451922841269726610451318335708203217304931842594947195425505887593468165745518893258944406452385325654086090623164788718898322840788543281202503015328366691425408751473301260391464087404705899083695923365925712281877483578099886773876355365681326386478667517154294649536517560545250891808696475417683887177056949494848926783623274040918544394050098751449608922695033278794189012824977193418499033682224185082161337167461531510404848155551843990712748827377690768798589831208508263626957196400366299962103395059833761715306110217906185972812814700304793289785672121771217787174522057733495679563397958443521243831886075141624154851327890201095141654477467494461987527991283802178843970831005442289025555957431061771007267657601369595385430666720889882132147865032287615537204499888325413926488605622822840716057496076583539127983614746550882268571342942198717135808223555570052021428656398574961103553965541901826987612082754021508869960385815788910346392999575217248190788311616480229883664282460910418357230611856854624032598492988733151131469141085144255179788264038766010618464026939408330437150087855046938824007841816722022793960198310951269383654375770687876917096158619250713523950156783372910907984349969113694143759347139961002420428393389739491166937344954942561486612416216085520641553898069831850649047255438899268107595332983683957863276522286438933845925656466575578684317793184521520941696355524261459671581370930330057581119385796272471212358311000398493953423467189011820326825793363322063287206194933057020754523710302039359679719823642716423475264583023564777154608533342168685903152296184625513487333310096597275660101648260077969380601904301131446558341872138935844233423765900307738951404248682216930266365463956876411309407791036060683237596893687013847115817983066765904377226429801503913011652866492903966531981899060528039450130765041208258519563488966970079360866050494280745776156421003910676933203385735786459949791986913179032172469953111414141708554543588019796379263214479387387089311186)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277775265501627528780447868113732866220990288831471433750,307103760846235939498375191,305891440447455566609856536,232139142824168157881972763,295005647204103772118824989,2456305175609279303395256875038,309521760131525973862299681,299841940814399215719200807,232141209364116480169130026,3451243450491802530673321440218314837319714681253784959387726245148715,3451269785193976638644090280322212976798280610231614472249232453941304,3451269785193976638644090280322212976798280612648580289418802603898937,2139382855178826843498389616699,299849024472060377393969214,2525695111463303382172450371654,257528946796050267701950551,307103759981456849305909336,299849024472148353088272475,6277775265501627528780447868074106695409703299684393826407,309522350517465499452094569,328834907061401578908137579,421294366515112613607583161837675411532695563157302512720925964396,18823819343351320592097073707628655,1263279692931679371526087973231215791356016,51428221676679906598649387129227854019494544758637932232194162,304684726615631593969072243,2495919259523102728636450879605,16876995224698504949186386939394166,6277775265501627528780447868103829345906707336810485659780,51428270719527080344873357226092143118686052945284152356649099,297423793973223811311679629,276877220794718876200482964,297423793991242609478187157,51428270749458633877410248990903608492714643527850360122521750,309522645683385077314599066,421300393734365837800519213550819685451006316782826439621991610529,2535609513880724191750686423202,2357267557714295065875093502116,309522645467177119419152549,3723878398533656460770491021481,421297581494720654632259728301221821609044457792178798809442564266,20771574463039640934310170202519725,421298585929084018889119184104499053794031961178293634650133117103,2535592584787088871020418611376,279289906697023172663294130,3723878399419406447471489759411,1393946128311854516463037868177495264999607,301050276248127125394176184,3109856503562993133414639057082,6277859085909085556909956811832726038207779852030720751807,37635411631660360906944,51428221658717685921879402273660435359185522324031315719370946,3451292825472243801120904261673629447013361473375004496699165454514383,10750184338472825820598848471657013598632688029,304677644092840141036861855,680607938782371800951978289745087764773359,421300393734407754033031690031857893049141531977534360309546105335,3451292825471924994146955993577680766426141162256260000614661167004154,83086648750900355681845256570205649404,3451292825471925012105888113099815825313020386673355378278807511513599]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7611679696219661688826639723359189907509843452271583973942447046697713924467835378538740420384190824121838591532138104493885007813888719854645264184127968153696741678896844057121619520806845527823302519105059446063293732100489653832798558180428601042228514210352823189747378224575772678992119956336593444924683819937725255599269619291181749218212043824450466792867842058283661035334583708889471582696624543566990989060883231534892379360371324051391154992275246079259978838098395189406374027444191476387317575361285130489323830587422519322595757202446085789618538968731132388460335989631079984848078732312133258309343753124470221765714588274375225549925426175350860490888240655108846372938684837845024931168066239648560585679059704093892222465640798607238122467486995064704022591927395453683262972268631773442645059984486690103994709071477893688629882790536288925020665141135123454840739998394486332259083384666269584927402231883288688155443101883803504630353147056439439352818317031611088691478393358661967321104287707283361704278727073458508631272260221404966456550797716261250142378705355460390188735294405832665838155716269696809136705444923204157625378158035640380047582270935301551363407526689146123711714389158570562098790765230572223865209975397968336385503272408081360856575281274130892380194302360230150187395164246785746484864897590830792850207515944731112698542254114686300059981455422302196836457389343484019533352410435595573489043338470855852823009384390401282608142950908217092210319094917261654855843739494973752744154483479727770587301567959245291200566999833613975834679114481896486917144194467180877808582892059064143252923327918007727629573967926249585295326753626338277079587959286690766297879804841916530286887045376851839904748183806961885237315949906651472460515309704589671222648048502972703398812379359418446014154400085852825179730401182728098186774791805933589081070341396522427699571815733284404287469327719055647182623971794473590857232480028979193951864609665579110828170231159151665462077829734470906021400432241416985978159637997664399282494373912869324088104964371920942601321642673497115712237870023960808150937553224357190432999246580963752129840272181860382090633908795896851550024208145281503222853863529680727670345733401690733347937169981505394263096960190629728309451768281017574592029625927478971187553001941404295002802471840008050428187424215229973296038047747395960135230385034620444123461265096505553897671835180065162665997388996492793091659255556646443622046693062532405430739745719885667255841657954405766202693038958118863003553599235462933713388378602120548571657395670530105848585732489267666386339720930950376529989657517088574354945265945462295020824231971514735032950715146857250892079417153238348822774653525384817289417476421987980560862556143234986595656753779116042159522614174745491841946080290761802091342755378432545493448260524671890709191110376341331705389207166560375851165111086013766661042534869254798465762400924891890482878542203297515729401835339488153475600086930551105674499216659917452878340803418709676)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [231612120114239082965531469119470246098211159218396675780702632432322806692539,127328409334577125270580728330501741280265910206381926420657331978586234284434123452005057,6277865072219792064288309774076278406385396563692309723842,232141209219941919270255299,766338758946249089618316758691046629479937870067546853,28272950360011306774583843999118312789155580771307096961963549224378579694,51427829312908767214658626465289073226733464176057041867258777,10304662507381364878620179015973788,93546855033419248448632016761049800019947170839461,8544974929684941735986105546820095361259950389785757148312909128673679777553798333920744209398783]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 32791737629499760126148089450006435743459442813110207313804116457262427334462566430271901773227619528918776214376590585361486874547095121681399485124184100423080653077125368649356226999292798937395356822757872417467135498467203944941963672674896613522878920888830919296563882792982759382669559405380894359545927814342707255739618623512796088891640227670043737729015183231513543949095375607126587966669223748843559075552611404395445149872088324625124037123184486283631045282514846173181605714588075699193993391252026720908404587856052481384877884015177079816313031491206673313815088867110436990406882685186160339429184519062185925577195802333805805209139474271922132666548717128424493403290333918920527216265576851393087399249863614512296090434319390133600014387004936330348322754882165923510946418792365176831119821522766058296701750612237364193087775747087474145403050560971143854510185873514007913218431327071026690008521479158137871721288728206569309195759773211540718040250416568055969299182764756780647085179291635315686798100258584463797006872880502219301186775225710840465658568393290264922704883100609798591128146695459633470295282816358867963423939158587837417196207492220408773034006387857573803623551320466409528805353754558422075795587317150274724092558572910050913179461748985940333807351658203083130745521041450675170309332198979111149219960955436412812660363679300333043973249055497570413037936974844499249124120450828342392043391078550628444440212046273853103200198748658502969685587053248505548751506369465478744697428659354849591255110917502536139216629260793738696374447196533760833994637450220890477897089823375976476982511815899495295390553551373875966018491789190684023891788651212806780686015394715414919118030063860386464202721996605412954670909796002845671782191278527771123279448125993756178017201623641330888997313033953759419872938857553924355369361278717506485236582101372772119418815269297534508127306780589346518972960163324446613035839712179934142512962821901352890818284223394777747583594433248942219890186798365764384874211537785719762076454305319387477440218751279586108466182959675535252701395273634397652651554526460025346664379728827570876340300319440254945977613685141112458051306321475526824758945477485305701718059606144267955754058210663045733474310516520306702948985180244176562506040293732002501692378905455907879551443433469820144709670056469556692492417374630076304811085289402571658475243484162572627804557342915804498124162634326575096235630073451533176114752984893345994373325771641739977865494050874633860114299812215036428490968446439932315146436396718760037809240316468347058811946906796134163559218496830513113162228320060264563981824215129868945282800537760006142057019408069991547365921746472341703760429882413022922528321751792259980668248562593741309871326)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451289534463080130825228712077002817896416726231553056598584848694285,46408252830416905764208795625849718115499338054782,6277775265501627528781113050048808415600261559266514845046,18824027328158990782277870131101047,8544864905370466797294365298552588407340599930660337171938134133600805867141572010713325678837128,69999533304794864003435440525742804232934194631969482112829476035299102536379649161105537574046481820,137757279540889691803220888449577798779914090855844,5082371241124410713908339927065040051802035543724642396388959766986232,19428586288742505156185949670825371433777319573180524834000446312276787832857392102911]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4793735045480192932923587099311062453813390537632158939820217564875409705601805842768285056785140773943409521276065662675194609409269159388502627510144741311182689879435064343572577785015462489342234879004403860295830048094141705409536260087420919541196454117497402240086426084357913781875015365052458484652687143882314702999020662878135741743351507236401236119605502158940932028491139073137997050700821912187236604771235415022509337756904550110384878267704050664420200206621143824199061012294060867794504582907681175878009384021049368076536469201650404848237418764284238976194901042099456274733053045455403198447229517534800912139801732214053496342265599243342522323354852142167360272524960416237341129060759667002176529459615466849395360145391555094882575935969798969714471606708320444511384524675051682882227652032262247573747998269486489108105855426703208985880533948802488888679759865766482768134297549358939423546531635005888947340974020500918397136340320419150796998949946509513902453825625816689877221038076176050264364347287651857255558431000056191682349404882550966327979197117965041818157779861260175265686509604597085243723359480388153646502886720882243371329937178823974858410378592507257154045749363000198151858357569815545615467517005550457351158627747957450080253808987289324896382046257002255990846141700111259218676902800338494102076560235147913954233540037745126819972209834396485777851342209236821796922004474556620135685809224378176189815600885101956898114471576533919633363292551401703803654247650848728650112684181127624794922090879621139491061072818560369026090811061898341848664112050681294432489931392894326283212105877226215280405546001557638053208598606358122108398906467970933211652611536323581509788419550903432849715377855525205819909435086940437573263823899831940027757414297395712349929611706612212772010616008532096481413812158837010823821276921671738472266886051496567793088821937515817325094993738542524353731387048969835396165084568735488077186122991756603341887377350668331882324182104123462725215583917362045173089590566956202348081919690341178802285915924235608714391432195692208942429128652104004802312018364167020687630517255713046849620506295775855746653833715808006459601619102336608536916769457440419221262956466814082399607830285201421473403065268376781861203376529325147226338397566652764147746909835731325867043706887301975543448201153630735447182840460690573308371704225232936558604606562924925795768977227495449169235328885557340646168292928210564645622796508681578894457737849045104389599278441075321399551399447487187933682653683752848025458630765733257525075798681362992191361690941332948688965764624953878939898003880533239768284352435598101650574566129737154551118779656266288979067602952196766946585784257134107612634071430742704)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [766329988464554141696832015149393230665374578123226752,92816461081100220736602829895634927973297193434754,309522645665315703492361859,231609027349945109145811744984715444356620570263034709116998755356892542942853,28272586346428846331275847776454522024167323652231249406957229876258684553,379621450331966111025315470,3451282953047379040827540902923718564250831870755287903661797802393232,6277859087372059065203363705508321089864609388479452036765,421294366515112613607627801444350433905947632634485765455251521366,127328409334577125270580728330501741280266641537254112539698979369390859969416919713267548,421297581200370750517621238984693852667845934498848595812581523302,6277775265501627528780447868074104272245401748609316405247]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 98596348513268986990680738823758295798028134525925229093269769436887724433858971546936412292829022853312407354510512099550882356159518783470721288960820799329153016021689917722409014457945641833727468182776902444297192647180479044735327709949438047041620120104227188071122513268538060254627411790900668357559351921623271653360026422926724343162295241412494400826366546284081392335840405899279950353036845531510819127516264744829249724946208973939370926397630131207815049125273990536418661768212839311583454147073841244072256029056732485750625432675620312832198022963924804063870847700337386943270344767894868345502841418894569681467654920346909477734092276430327931721611457957736190015689694567866192592241532347117505252749491614129256457584212074820251398867699890004872023491360158188627692557587526298288253279571163498532575058793177542178457290060288750752557029828708901254811519009122565976516649459036161268342294506702513808005503777454002611258742388447607707379985579708647144528095956891053684812695278785909208612272910680403368927525279254526101165420095174849688148417716252629300145928766338615915502537850697359876281868502974550726350857912491257982102413903199242364562437009660787148105236356484345720591501167116834683201827446121438990054101969786533985538271297485406942999738164994901275400723877050995294669161072207551416034691039629562844556144712769767156792836540135115593940013635326495513228809085698886748346468532274095357070801245001462134089398794768935724126813874546074300675428126536973373166321730862622209331195426236551913836570383568796502123217683601710519637031704872083018961983212107342273150322910440633669351447507618959643811915342515085092174817616532413958876808950447193090756273074993613162108516065917911352688886218493113855548611705680840571877137244769795708338973937420258768123365350678298218541480604578786205160140108857682318301266240647593521207021582333186120419310106073358052169799321610717601059519812082030121301332606020214233428092476250361484168762781576481187796562653018530084226195668891110392586121590925729111166097293795876258082506610557375441227710264712145882321309645723969123585848132433229695964729890130319206968626257715645164126418285667043023052703396701518289959767414976483030735717042835627249362683912998993743390077977514344595902971844836501104175306772061911959484996370310869517065498190482311511940922528109729204985361280763399709976368827474738285831175445754212205897400702630094859618509956898246982210991972636115852418520724334956372244704514358089590005946918554799219094756182963446861644979952606370094863047586598109934154952960609227085371979115849685838509898251447786623441909276081046644661427916995301895134235824193481354086570542047337791557887246977406301254702405243880862009024774709191886034637635892377983631537109155453897356943367445681175273385)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [766329988464554141696832015145764977467004793834979328,421300192474785468692798137860052788048601700163224304732345876481,308312242935166704253452290,6277832147510906273707368481513889411236223424356645355552,2525698735879272693659459174440,766329988464554141696832015145764681508302146899263537,51427633153479536380884756597275265982644255197358499548119307,6277775265501627528780448273791635501082691609912134615308,51427804792980113360436892731736599204077753815455454251467021,51427534974989332715769428935344310730883162003645885647700238,51427534974989332715769432258901078024870295922913212273803535,6277775265501627528780447868074113949850875471876706287888,51427633153479536380884756596869548461092137505159361833746705,6277787250180607468369721264266302302379411270350031569170,51427927428554767411022957491637850929149129924962928548921619,51427927428553305017355818647494721582887682736008812377162004,51427927428556959663478953846015156456398204349492412447736085,6277859085909665398064519562378974828417420434363280277782,51427534974989332715769428935749978736042338826242687652610327,51427780273051459506215158998184214319150976839832702010278168,6277859091756563977196072460119375588013458447447249666329,6277775265501627528780447868074104275787699177852981494042,51427535013901813898924038133036880083572256120515623684161819,51427534974989332715769428935263062227252832043423527618232604,6277859089564311521199718082813848338939033917963350851869,6277775265501627528780447868074113948964999410774420242718,646734718562208963899618658173974011520402539157644115270067962149,653316736791493788068238534904203413540333482620178434723462398246,51427534974989332715769428935263062236924829058280506306871591,5513730387798820950623012168457352147764234825070435531751126708338985,370025925398352340079526172185783643518065071496517572909784132927193871073578,51427804792980113360436892731736599204077753815455454251467052,421294367201682589267799046391841408190423196179501889043519783213,6277859085909085556909956811832726037764841722505277489454,51427534974989332715774878106405526346751633612610934634987823,51427804792980113360436892731736599204076720581614544402792752,51427927392623382631545561399498761310782215020852298156097841,6277775265501627528780448273791635499902027931600685383986,421297380333115218143836796242755948028400206606489918722184331571,51427804792980113360436892731736589286047525359592936882585908,421299790740181606629250109182570821835749040447707061957491441974,51427534974989332715769428935263141469923193634478503685800248,51427804792980113360436892731736589294511777200499199336268090,51427804804964792340376482005132781484072936191834340369645883,421297581298549240721286354312355459203587703083941034456654299453,231609027349945109145811744984715444356625887175017848780490478689120128483646,421296978598604154127107948733361284592415255876477125716639760703,421297581372121011362230394295804018250207508386045447807784206656,766329988464554141696832015145764681508379113788031371,3451243450491802530673321261774233644554612767325146385041426476188046,28272586346428846331275847776454522016191144242522174216053902006949134735,28272586346428846331275847776454522016191468800694749603191299280958800272,671417286922027054531943195912334269095143585702265809322829431185,645089214004887757857463688991416661015419811852128531509251686802,640152700332924139730998781443744609500471604255227791919205859731,666480773250063436405478288364662217580195378105365069732783604116,671417286922027054531943195912334269095143586292633686071666033045,640152700332924139730998781443744609500471604845595668668042461591,646734718562208963899618658173974011520402548308129988121436897688,377257188304790596749683625446392529325257948752980114513075434274312793899418,28272586346428846331275847776454522016191468800694749603191312476440510875,28272586346428846331275847776454522016191468919553924534817034357817229724,1531978382612868113999141738412182878851984497947392073630327327303291743269066452147908133278,1897341152050750334122489814914788920883326384519206668354508028936574360404378016,231609027349945109145811744984715444443765427797754716630455537115247112143266,15543018717599746737131436563781950834029177238613161819409969470728797894751526470052,231609027349945109145811744984715444438312269864165081499509897932743011221926,1897341152050750334122489814914788920749451132605106962342397494657162458070008232,2282725272073326789298577068236240755048063582891259884443028377397370757170643370,5500250414465245630725678660913842332427505397847852681107823725396395,22828642208924389910092975982244583393803328460563138310513635119366815614933482127789,15543018717599746737131436563781950837318002019189402323321823528400358093681511186863,28272586346428846331275847776454522016191874607374585935120942881068827056,12550178777525178112077019156870907180739838053640281945039094695187057491237766787944449743339955,1897341152050750334122489814914788920883326384519206638640319865744598924279136693,15543018717599746737131436563781950839510834381680513235524111589709767736655681733047,127328409334577125270580728330501741280266641537254112539698959557513347587305280986137017,290169647480448267692196282,2525685431496448285460685865404,287758586387105632583107005,307104351142046298204029375,421300192474692671376818994676417545062944944479766952212301627840,3451243450491802530673321261774233644554652386242106867735130077938116,28272586379339740995770937446623067880952800851858088309036871608574427616,170160738040838450701179124436231832034,3451245102625077370149720865235767370216197141005892090534749260759523,28272977338066559751412018179240927874597117397072581736473660422033261034,301049538270257990450397675,2436488466673677744489529852408,51428246235516290194456229444624117670788561244729136033055225,51428246151695882736428099935680408575089603489231350355345915,231609027349945109145811744984715444356640511279308091099506876377161651077629,2535592584787070889605378654719]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1238438136749755969108666668527173750282420436188694414637072623573135359439007795460832644207174824497419586678341904081596565233999869587278617691837439342983051784123179032829882834109986337788287764138444704508046083183486251411424507906932973734265791555938815323754013079964594012363780071232735901877969291756255685543492094470654569794355052368164805924684675944846604024931897615004823946612246853746134198146952208527184429256824693222110656354751540743427677482007452711678097103623598857814417438807052667729281206861377186969663788836038797390516155408781962207192139161782624410585389622669340627144861530374339753143585599915104619596875141938662599265758840345165687520656149002386240419678986236752546735738443385869894444023905686679757361266465777324343114979568605495787311412474178198984992622329666242855436338584303557369702687144051656050549765657921026813462262042865802104931847187011766273656988393618915382348767546452364324162682055439713243117420141745129697187413367404810112438034658866183241893341125034280929449560698854925144848578541579513129246437081136135677878958173211170251955371125837296072593639895382537216313627815875399720630747992752038921506529517122101228959144609898919463264043002136076139114541875635938206085416093219180026763671341033627396559245897314342379108232934446150545728747284422840571877437118014106210733209046743477098767694440630788861505281633877663102901305222979774848375250005002812243676472602624815881486303674999569312507443888506621436009587183653745607086392589313514852601290864552982805993264154838948149943985436442358556835508680440977955430985631813207695465525650650979147000312683061514331590391515976891166354848203169258448593330993030045858459891049548403857295348846136015139910376648649043857433598809322605097010935375570915316273281013397482485316002253285650248773305335431509480150149003951481022967271301066851527832257934645011143078753095809814635523584486317009141654975318014736383649912915428067286682177527217421872804037289654102408023113442714823133516646969380960748353296649479143997983025758918534618594426785061459643140440428513623434416933193155680735049368998795712037640274911716468398369171901104309397069032961484064161376669049708572068448544618498927290381152957082832675269652467994079201256887339671540648411618147493461143555876859135760840508170787034964617954537047862989022212937370490279104344648034049614121840791430108860115949249874066362086778718597731774606975317320700822514204794675457591986463052198555602726481492826681357872632144006731931599096102800263275919646438060211845607708513086044071289401874286949695440584557862266645324510628543782975154148686239064449548278797175811035544914933815257051521816953895688463527309586953541482222369963413137193751957307366301682773715829793506297972236639545470494546385571692506422578542256049699519023045551644091118541743083149817665193215497064202683942609245695995799523721759476110200323882534172420679866059888241280743520024080121337554215611318314241961777624489911431087981746845993760368838079270739549852335114098509839079118136298252476876338770081805821112319370954574642434570967938312748201016320218254592687748788809322888568524489411812391826381279458708477002902997188958304080036342069762)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421295773395070959153561259726510705596588343693306747325194191361,51428123599955156684303290659088187204473826618190546335056400,297431321127621364546650642,309521760167592153471828501,85080734083975371739830841334800859670,51427657673416229029362365492312893130988841842071444770931228,421298987393857904030425931138081701006108848241044751275861099037,28337549971198377378337,51427927410595835291500822432750971704732329839418123933336099,309522645737445873887756836,302267762221753456221340197,51427902872694728777323827665946326915508454637432046770995750,276876482852898336198148647,3763488853160849721467804205608,1257893372483076767402978755113,421299188604416386819768176626430407620991939785231726058105356842,3451243450491802530673321261801464213171000192936205662101897606611499,15543018717599746737131436563781950839510834381680513235543923467517351805467799536172,127328409334577125270580728330501741280266641537254112541321572137682550935526924555698735,1043074329268855810216597326483470264543418411412498732835553612957199865452033017265974624817,308311653486127635640926772,421299188138415009507896780946786193870062536925722643697065280115,15254214270175963456093280316834422,15543018717599746737131436563781950839876299015776096068083200480518167702041969803987,51427534974989332715769428935263111759362251145758623552258774,51428270719527079809633693060402793634155454017056097753645785,6277865080990273759236231258819820060226932984753283285722,309518217960325056939213531,51427534974989332715769428935263062187347063114617306526008033,6277841126977322868477475369268335053548948418652890612451,3783299521305122719464814527205,2535592586410186176729040863974,170161387176930189171688992230809027306,421294367030043088690819494255706541169395607504917443207469744875,51427534974989332715769432258901078021242632876238598615352050,51427657673416229029362365492312893130988841842071441012703989,309520579377813059704046327,421295170793304362032207926044878978929821738577373467382035792633,51427534974989332715769432258901078024869410281039290611024636,6277841126977322868477475369268335053548948418649132385022,6277775273174689541620306585118624257082513513741735445247,33207904783999414321923,3451274721707109151858479654697386955650664525989766437438525269099268,309521760077504773130830597,51427755753132306126292592917685819567895055905581808743629574,421297581445668812644411684714756773760499782254264890870142878471,51427534974989332715769432258901078015197413428311898507723529,51427927428553305597175193809290923262816357824866211532653326,421294366515112613607627801447674071832597849315701501502105600784,421299188261113437500336601881520432304197788053631221256475132690,25962128094038380723412692691305235,2535592584787124941598073864981,51428000952409344194210763265338088752200115958366690656666391,51428221631767228882206366202127974170146502295850395202503448,1279385921547391839301854473049419986881581462852689246178408553249394726900973095520647136027,6277832147510906273707368481513889411236223424356645356316,51427534974989332715769428935344310730883162093717878195110685,6277859085910245217439681358580654757092509291762435769119,6277859092852690205194249648772139212550670712189199074080,3109815400085126236027799716641,421294366515112613607583189064918118016996327281877832930606465828,1897341152050750334122489814914788920883326384519206638640319865816665316557570853,1307904425216074644509612712687151281136322975375068327020945437307627757916746758058668966707,1897360153718435230021661986579279740490749923443808963904059396924779922139267895,51427927392623382631545561399498761319246466843829942261007160,421297581200370750517621244433864589404524645128584017010555765561,3451274724921794409995389692752755903014616740658911230624087430939454,421297581200370750517621238988017490673715849885101486171732853568,28272802080304637446064973696222986618452530527763077670228137039495447362,17000250148127180120879414375559627200335115733138529202322548284051351570815606473545,51428270737486012285989530696734037210817106849642064924394315,2505862675569754654075947467596,36749301304219056882509,421299188261113437499979768178942987939838288760666990943189353294,51428123576009914839528345383540827220494324345265559593829201,307103760846235939498378072,421297581298549247663597548486762717037303570544826435154742625115,421295371660634732789851989838716877681569715720851319494783812444,1481084322829986625290689945966702261060447,299841940706200692461290337,2535592586705766480249178604386,51427927416580684005754475515121351980918821146657920092750691,421298987271159477134112338201524651254447782592981374663426065253,304685909207006681148965736,421297581494720654632259728301221821609044457496814621873675715434,51427927392632883551859633023165323233237986657330723426681713,32470161148235592418163,309522645683349901532939124,6277802215958667201816519400535293315397284330284359369590,51428123576009914973332816574724566069708633981155728629711735,3451282952243811938983430348265802583870493134201554400376946494292868,51428123552060286527332271126716430515794248263561615292777351,28272869504860502400006808029437228665014706089934064812694402536796603274,297423793991242603572085643,2535609510633466722034417910669,3451292827279730266999921963493057356253533618052959597411819769316239,51427657673417325735409738831297747574542054143193582117602192,421299188334673223461542433380143645243053129574366468808002257810,51428270743472322635663206472251965926123709133922451334644637,15543241092694367154726900592034071862145500917207275520565351931021065302682578994115,8544987157869528608661530524234426651875499924807509987756777145915226246689697894761369406030847]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 60183568673856659422953594839798270803976247962015057574355243990584080017166696480739508739970196894629259587137981040479706469476318284521558593109484231795720405674846707922714707441316714000291061844595458039734024144022038729502827094670998198476408479622247043212702487994808940325381723299063906061209604297223690298658299248271743791830992270272899350768142279021377561643023707754101346770277732793503958656996216277576614736851211843357786693005082599479760158523879809831121752624380881990695403513770670242821913473555928139757520822029210786980588067575064706195245848330784505547156355005569147613243612932181081128017644838720117720410151704144840217100254334476382851848492013515136641990116366525078453501446400603893157451620988072613326197668200465110026201621465709645408157567319399870595321204352248533939191228873663731562403259164059020389674352760618854974009418878566843548179675972548225664127406015139038477409351555770935410995547819601271666063927251722488018950720700422315134763669407962285324015189961033101781956028842845114068047454752114758244091522854031048092197654493939963482168896257831873950611338442647347250964759517377232675334355674336472183211162376964175472828287662823436492198049718091180808215890171472465285862661303988729293929538433934265947940738695498016218816863926997288742769992408537884196929697623998556848549994460500171604053905407652216008378897530849390000808761525686643902053768019019221736557042854633935027210807568782933646443374820428610506820586106245008579735588409541544780220853502563489905323168632846466135130903576703989996520416588525681813496982738359113560891747927785712490382144660211593498108182730876145890047790289987282541802358988368951005649396288531459181054583846606368536089491416726640277005326001654161073151983136256261011428611688362807289639420044577251976052227345689719212001617747643186179454529034287793236441845529233690165434115867671882062813032668688500253931057211793441286428733103647179474644596037214070832706709629684357825597933442777801515026598046597473680274887170675653379825300256050531254752589832402738934249255723018167932379306346652247195278556641575987877626144610287175783280231127373621444973105737083745234582810287037508238638331484596975431712883342306111267636735131291805202395634102920917770323100367633198339385116094082944476315351395624264348249490491314684126043637287107345898083867354687627581422326041638355737795437151819146596254975706157125179524480486806440343920542148607498879632811138030456353638133520651613333483794805835446671041774741125127639636772595269725589096654413407103384603041450695085873515356194573526995823396132358136449203120981698289075842251411583971035875082215128546336403214152093367687133129175539801254217288098462217291749606350304508008689213265466549498910623913871315432475829134371089239968122257008278205977366632458063395570675466819137608184919584780299617646535023898345048476342305614286978031421601351129028897289316868423292132556688672280743577719089349092996074088198862615866295777375230095565032071213413707963244118783813945190242180168560606168308287161037454822332065750491600984404043466924419552691496205949242542669255202254825209987575549241496354287783779627152159482861208839238897406484991157985235724149042182950239092867314)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3050424504739119251528302052436,23204334446100956482164211436700758,6277775265501627528780448111532358670688286237653975975310,19489294666291395492994974742638338821177526908848225216932708339557977424860313077139,231611346849017508351757831354027888748177222925123010645506699532039330481557,51427534974989332715769428935263111759363284469671525948343702,6277820174889493258950662556878213733621875680805649663416,28272653800602989897020114029169918333747437651077672207203995816954185145,3451282950636898414653093926945574225081764936626289306420108596626874,6277820174889493258950662556878213733621875689601742685634,6277820174889493258950662556878213733622091983330135524809,6277820174889493258950662556878213733622614400886910502348,64283799590534500514937434356203382314621741626972726778381790,6277847118769775553106640805982304768043890671133874472419,1897341152050750334122489814914788920749500135260110119436028174023977037527795173,6899547186746712242242328293380216535162201917037511497753765678248250906395354003244827402631271957679359472,12683955004164413131347497715355430896947935035449030516327157773369630915485111814209096261617151]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 54442488979950819455202206745302602057352031248923631232044792388421652143514333688998838505253517233608596245763813701466158093545588157493441007549401949625372742008947611915129462668715628218703569671016605530364163133561878336066781689141642691905311067874550405508525409291506772059455219495618270650230549459640119467959075331136496936739352840388351662633398245030778046997303030388676566152766956634348551709104873875696546699549571101266556496417851724799821022437501122490571643462631636667474079234141556060911812255405721415299009812876582725952624676428958313965368625157976294554264594701420666317141277783454298157985120587348127462014332984061148604008446123483753505512605096790962325966674382273830646221404539513892901895119011883781322974752947295955521478224885655679457853184181476419860939977577965919926775733660629707280864047456814640390733963471666949243301336082556033165418297832430150979342558784810257071231107384823227287394537689927799007263987694956263825431284910735134416221841386931272875941433826908395300347856106060243726134313991690807009838347960406243447331006170148156592369484975774502481272707296173226543367361505643139998461428619617348765632787967756609151254914416964887886859862174739876257099099717060823919127087266833814224323490795864055986663241600609291118304096172808488833763401108838181027045077841862098105326473979271315145563831875717255316685059602781204914406594013864937790860016177282423398807420547064791928045762642795840329519528663703301313616584937391755309993462220588714048113370150656079814856421247904213658626386021841218075759993879003862481762332904383169215732185780142237925970017442024788629760644608363135194512974857253532339780081553047279720819704087989730337907714803628014414818409231748659963488433868270777600964555898527304908425157278882427561164385088451754008155311069663237903329025849312194629395955001581948435065154800739820799521479164955026631120703727547513641997079454531094220813014173324302859806206529282541490340500144282782580355315818215172979008152369080244402500508272364006182454863751575242065665335939214641245954337598241862521181329905165119902232180999696162707253278228955542780999440584922391277596501267429140449260785689141692991426891936027966160405506216335350429131260253050073274041659477813795835043848203242692791963224534081424921616196782216120559865731041351484956731405613259287171587516688173423889211035028603720839701404958658936851916708019523030054621063306323335544989530857728924512204359019389849177823839136291774843280467680489549440237213090745395223862101144577055695776154182896904456434401531414241138536557370778465383848555930553866069388953959501028601309418099311870669753425832783154171618350809914841450251420284518351912234092193568982556124617315730765630911871793407938498482280832741794974962032750068814120052)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [766335470567565095086750800400172574905014118776063544,696981374102783336584288458179772557346363,28272842528459593954424531808450012729949861877013721882504353202761385536,421300192867137255882480978840713944671125573415476412965446764146,18743095767405553096919518754424441,6277799224264993991419834082577573030912124281482491741818,102811064545486259094134940933086471624620753335421191155752615488840555490115092656242637534068000381,51428246151695882736428099935680408575089603272909018553599624,421300193136829520619131209876627625242226173697191287710943561353,217629966953473944232969867,6277847119135150962439366535533225976222961426047857608351,3451292822257828244230022874020288038658755815665232904491780665525928,25962128094038380723412692422674090,90622558075951221902411828554312802548445548660401,421297581298549240721286354312355864861690550871993958913979729590,3763492480381408793662777607864,51427534974989332715769428935263062235712803645080003987392185,114739297900533096851906968536492208879288851187388,421294366515112613607583161837675411532704026671057483252884588224,766338758946249089618316758697091848873821374646732485,1897341152050750334122489814914788920883326384519206638640319865798650918047631047,231609027349945109145811759953050641638511052765433668179116056373277444294345,3451251684643895145234934284104672313047594607612231147430076841477841,51427535037847056724953551544886052388842237244177832534623954,3451243450491802530673321484819805234380960965534590298358423104014035,2525689058273907129348209985348,421295773395070959153561254280663606865788012406463264552150910827,2535609512109836820040680785773,51427927392623382631545561399498761318037541024129532925593477,3451269785193437188240353189762612041054993895414567732925464726226939,51427534974989332715769428935263072145277894600147938730526716,6277775271713767745443966417461188215018809205943805691901,51427853853801566822226642755615424530246440551144367360067582,51427853865776746621332065291688053940529905813494455837411327]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 96439694868973662514298109288386202869597446327790876841730619289125743509858346789387614963620653189294994024785747856194814819919265402703093699572847422412860369223750073371778091963729278788733391058342434398495288491981425963251489133119677032485309176855124746129167589622676778692426996038630082861242617848574403829811281985579304144066986874867709990376270498801986265569244427635513722207994813969951760698366087404211487292580244342502496311224012251358288920589720840307826254949246637303772133862769871388329506760158013388930391534708235735897790951825415121735978677957033201974950906694666288621985675272374045331216655746536658265347878978956654193679980774313344106163339408250806956226906912088007537939102137652946089316330474307049817156114843705590159135927360006659776439743645914410056476800508079604227065192916076886126810584632271565104611123884078049935208990641179429906484121119248162306609991171451834093045988626406998957458855969024424497991645558240685614822075139358444730857951529939843013009931761732276085422594588202837073033204095272628084981124683770042393738917906739149150629549640803537979600609026418410364882081190752105161626805469170106128992395770745435691179688893925960354547965139724209096466873806144041551192590499751046949903861006971849760702598292005477193392990548982877688348786171829594675213824068021356788469146539345981857417179317445709419487095095286606040688273060531129976339157336598379032640740269633735556511464984995852420882360412884553913832050512269361499247904837667281975455690384674377794707459845874787195309253496938206170960050611903542767104190542008007153615987815198605075115102655086023037103963219479838527128331801089676863695561132433438458530173489609428847832494937157612385145296947519968890767988731943071748197389279768212174110530793899394164346834237801759487920056398842434230831308389614734447870790542315767719497411310995395397710132918481092078592215784718235940050040427414591020431119915809649781304070954366328256423444662509795840693151193497411824398637396959409203320799366206171778339639876772476173305283182434083470445539353995756828797150105545814581601640553918059893702191637518380659728331661895333717850045106483507550996595543357592478405046389384985074808021772252104535844573676410702830574267511143599861662583538821643682500701154574650441601501013261088205311288569974633319769987810217456305016732691020352242852744475735987656144310098931634732557465041115487396217899891328649979036774357248859137573065211752778240260032814040564453199124481316697143547477248511895699192956932336620557489161301150168961626889177470193550962040659062291342697590639379945251791455262969625431485031616135042783314258153843311793997445903773140911497025444101053757384129131895295403235471611942127417094995149050367885608616716492051331632285516308381958137855025752997746879874216346461923217867931572432669645090133052390707411027462533859248274472133346376)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [51427804813944259113783175288510555720352564751492457484797952,6277811196886407006176540007163722642702621302881883801602,6277847116212147687777560699125856310790395386735992522755,51428270713540769103126314707440500559349558768545398057617412,51428270713544424329090604468711531200461230195566481270654981,51428270713542962827453273565793327515628513912546825338112006,766340220447886420521234962375878902824828000556828679,6277799224995744810085285541679415447270265791310458013704,6277775271713589339482378172476055929272628019051757848586,766338758946249089618316758691046186541808344624285707,6277775271713187904289403666865413358542974376827384252428,51427878388698921204216820927451185804087970408330674606196749,51427878376723376074303556062710251755667762620522395157678094,51428270689595527481358821417199371990727239222194204583413777,51427534974989332715769428935263062236924829058280506306873362,421296576864093088648699025258386626327997033175874073178548750356,6277775265501627528780447868074104275787717192251490977813,51427534974989332715769428935263062227252979743476906861021206,51427853865774187521595773707605676055787445577446481294805015,421296576962271580314044194769569060546858872515506140478021322776,189495696172393796087654584182842801265548422226701375717546620244838053327517629644294169,421294367201709529127569186244333257392408462390282348890365904923,51427706725250177324924740045428654506855914462345527106488348,51427853865774188101436928270356271830643921412275597716244509,51428123552052613465319431267918295985988484838678142632871966,421294367177234497804013769848246922156060932298847583748842866719,51427853865774187521595773707605676055787445577446481294805024,28272734691963934466483812308811560663271302171116828650427959776671713313,51427780273051459506215158998184164799129782681788589465159716,6277811195424593158412857660236056309930521206164867532837,3451243450491802530673686949443012442840456336343394576046095890401319,51427534974989332715769432258901078015197413518383891055134760,421298183802137347638974572669649623058023349931678669732815587369,421294366735803944844568838900074648653603291179123994454427715626,51428246178646338482636135091482333460132556726151060600932397,6277775265501627528780447868074104275787717192251490977838,6277775275002547842852071534636026731559353670676761561135,51427804792985959946838261936311440316492831361794409751660593,6277799222803001737694563490664774412393842997873427630130,51427633153486478692078931004127441602918073243332874064906291,51427633153479536380884756597275265989898400410856633302009908,51428270671624536590649833669232902415670112039475488654379061,421300393342017047785319128919318034975712669239848969601753040950,6277775265501627528780447868074111531113720469486260471863,421294366515112613607583161837675087014150367358959042152843462712,308308849310788272138176574,104453906063392982405269315785388540323477172735233891257190916067734046063848850679043807216575432885,51428270689596989250605094702485053373988574776994198587721997,421300393342017047785319128919318034975712669239830955203243559183,51427633153479536380884756596869548451414088895277947096942924,51427534974989332715774878106405526346752371914719447244622264,421300393341972150455020323581670817777651618973511812549285530087,51427853832845459506302532783288004011065051932333579152148968,421300393341948203750603437418355449692442413389846736694718548468,2371653599920868734356122759586660617549604719916173900049001825935027598087178751]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 288691889083034792485064208034057355927688296859705172639186410973934337671482283444251373110552978025098487561566686096981343129465392511421126585942613087948847121882613731856390651794501624547985236245625534238255498900651693048594525877937137679778904011723680676490103586781044305285119665064170766471237402227097910514956362952184206638424510973688960969796365440608902215730408277011282973173118925503027247485868377166828719066543100960738107651621820492234374844109922201056347547619165479029912485945921421250045953798562044087946373455210030878889174862034605193376832367241757995159415419926214814735980102094613572129984760276630216156101609878371593005932554098310954317007863718841541086076178164718457944911240803872013274750247437506842478290892667756681008085707145523335714618235811621414925896298205074246882198388454330146581604845997527024338563178266017401796946502484078409056951092237217212923380252534700012951372181887065321968500006915738352832501834462812128039015925352418665952454795248705991343524961753265011255528547324933326782460440819328340225987729367330148305278585356662221626708739043856179312617748378952414528727830176866914769088184006943355582087793727260582846078313002501185281604398065821258893345719084763891738768482701202921039071210224151942693734672000782777943943643057552186090132439829091307198216673326667397105120537383530411661240922789149218083629099222017544906108964315920254451146498254302866945464006181371481131196610825552897324190543037050746209145471105228726455564064771830263364855909127513256677158791577094448943213615247627639918783813724652639655545143994802061843004819139948829652055407402951900502914630837311047254919139753608832085962556724877079177226540291680783163276873940066838769741082736392172462553169131308947186944373811040743011369365239566030676806133253043898276986686889444949169569511729706449320196425224415099937418894114813883019129802113469597799378849568394956165508683744708428745102678458389799075655744834268927452198644137769823148770324275238367004487060304882166715696844474114830688757752782236023441647098092959638480166698521413801690880580246193364371003434623185256184282239928428107154395776702030549048465567313449692225401973733115569645663216886430516210107769458996117194376756405126360849165393062481070227413439252044857214686674390873555491589247270363481598134074618817957392994574967206575196451534904528042897241564992825687459177945979609108063405391589992609348253780622789599485954424082880829359058090445159824362348012462289640788124598963962189480133415128339111768484623464959306473281197511010033497754675938869678729218378660244829205022380470834851476107987209025372840031748472116881521912641201516851871727707215680398350939140164505700237551944459956871744423348392539601671825415512132807236935605750295735046568610964332768719220437084385978977418172353403219362758713640339872552313991272036910138396820384695184373395617762133220319402074768316211070772276983385715600771428000042611799014528131697858254691908310636971442393742252258)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [51427534974989332715769428935263072145282027265445135138441782,1897341152050750334122489814914788920838724900107484525820814403004705536387631698,51427780273051459506215158998184214316731354096999585430129312,766329988464554141696832015145764681508332934299667105,28272586346428846331275849603643877151808922601802277617182547864917920420,51428197111838575027984632468575539766409228085402017821837989,421294366515112613607583189064917631150019649113109092495036533414,51427633153479536380884757262051523151930224042730521588157121,6277862079064438810599133292929737374888867587025026697922,308309292014620640293997254,3723878399419406489255348456135,421294366515112613607583161837675249273427193472836934248765606614,51427534974989332715769428935263141475969446658638432578063084,28272990844371180021781233021802752727445880251115975216582597460989594351,6277775265501627528780447868133539906554336410456466672379,6277775265501627528780447868074115157891179313373784591106,6277865072219792064288309774076282033162855407579833846614,51427755774086951851354611792018149741173054404807777729137519,421298987271159477134112338201524651175174884804885986081026362309,766329988464554141696832015145764681508302146900020167,1897368297447840591912107662584063078978194258276041419763541077373684930357218255,1897368294465841324396156083479007017338122754305829359006118965925670049914276826,69999533304794864003435440525742804272426504850414032307184960225732107918143533461744087690581625835,70000534793180670414209535458824163976703281831947852214196504768939140476147533264077737986968505343]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 103411289165637511595664477374369928578935392652220510451679304199155289079540610670791672350194178625488578460791664586381479701487105063881506486912787498494973767731328734578371307006424343051231445842816161275349791217223974071689423244757838692032027200133113094975657498553140155051848693627980219097875819501426679856366255706784188287102160921744042515273696975145981173477805162766692766360763652896577358466449407222153053796627647225887951442743111131127205356343629626445342801128698876998073729273954215444756585505117656735184187125265554105383414053136959858054082324042258782328824863168017864024381775120064253472314965021610518866981340222481630530107438934045218450872461349998358440754874446280061889767107624081315096510589466947515172387052136652581833334978687531438104420674772584733055866007163466802654805353862816004238296184333034400373354099078238440480983404413118464444683544816596816571384344875352712959573009511053956629855339539610341804695139499956147757597606718903042008872995875565631925260417495087400787870819903992910761336123996118199272405988128872798189838104788132420024812628421069203031905627817226940453440609857177881679739620534559469369540497240154774884386411106022996207158587840620333502195935451311561651098393182883168868854550091282420221104924485410321068139639461282255528512466490385512275815491225693004951787933069242610624508493658260040810815014039253000846725947635042211047172166738706380799459341730862936901752395852792205349560303499208351216014560377226861179368998970610708909539646879446623415255611373527411761966538524520875020428295056407727824355087270065704840315129244548871869658110816831737659382061398156450360619190379918282910466319033617433286711529403099344223922282166668978684805737001913967312970368069954205475811548160776355881004074335279796533542893988996750908328691044985446934328145740343199005378179128880577767242066504992110660546282058653340632805825668420829379183556598567558549480883746496333731077692943729314121292689537663108151088062580708785535699222211680061541547709046048720820188107971955041581485683892186210246649395460689973571614424883581452381184907702388220475153139575017030667708872696425021213757376911877450467796009778139482132750967143796780737389566391548242409736712650941034260323020795555415096707715297977338257437508294235666614298412107512986554010541778391043143048147544150178100022187106283161308183543406343816300108610527970176361980038411644869179680729010392915128041559937329824041295364140977239774099746155716591708656647684905505910345299977104424308659167836556473385604552028393212822599183479777453134949569544683538592944603881996744852459901322908257654473418320004366337981335387852258620991183722027625201125204321964091041157204899775850325267430136858398219501706331454809265502078291879003777368520549984658014857983916241009012217657732478672349992201156980671182517218055034282361563037)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [6277775265501627528780447868074104270916389518364567162190,6277775265501627528780447868074104272688123652558908837246,10480729469316233947560791843220848532533939842664700559987666744974643583383285491661352698105217,51428025472337998048432496333708558366201618755147454978739588,296213834991799473751575942,51428246151695882870243462157015587946611082429321031617629575,6277775265501627528780447868123636386239873224272178859402,421294367054563017344673715989440093554276908537451890199921708427,231611788749504975724465240422543698521999359454647396855492066114714891210127,3050435381234500951667375230352,766329988464554141696832015145764681508302146900020628,6277775265501627528780448273791635499901937859608137977260,3451243450491802530673321484819809222632855739606099398056982372175301,8544864905370466797294365740358744042590034431142674496342410882774339718680711317654420686392779,15543189193408193811797760876058759557169235041918772556080354374788392718632058080767]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1605937363593529591813366799730073384775282026065691660143182853806151907110574673317737147627307637432841223017343295004800318773037966531775856157083104467038561013472341374551765382116431617178772844504070987932845222413517646338382999226532746845311990542053530891825429118047528855194898255006913824028461811392240290480044966322983120099288585710834100075686075670289140209236060598054405828773469113821414595311182928252011164966803457660052203478709837998398134781956449704672233294086669778074842413978324221740056852892964968045043012245622437794859247474662285232796215225542759547018128517237221023880595044525997338517548375396308373442204469957428162441925858854715452981557272611165178806340826907806496133851135060171780305103563387067679553118708988773432977426483720124455600397319958206701562239353996202560545084655606430631204268807314915643882157503629905493699719710524755695964029742272010619213901341948202394413612402232418054472423921477436765849169885671570193264339773331076068182032042987839200359455327584231987993055939673077866949830179895456731134492801298805244721206364787062218623888243473687380551782707763892442053769960023545467745275231244336337884398270734012009689427659848888248932150021804677089034097293024481472626425673876167514231355421020800197049062791215414021967355102171948902481989004656899415481088185323847480036449740959934992426825188690666443362865464137299639854421711392436507354625526851984850366005315434100503990956859043624852260195877778721028038168041295738369395610208254290632997313654204175100934208297553458150518542002047491824654963782556003371492921668496456715779567761743762451869243627347558869578005292251824572895493860451092835411830048114948756383674474585976105990655719619960666368572424164576991713867446797433796198832112771116052919713753686750505847517670518868184125742760217587183152267432856054499972178055674104386830912404782777803432848640682952155136590300378827360656974468807831897205650345642999323163079512728003791987068476282050205076765346292631242967380165724982926064324978655813520391347196307929923643774769996969219963898825018167295865019027768915523432716023169683746290214138311262287524199576666497165352579499158040180383780878195330157899713825840800616594102084355576042151315195030444825420619605251099225064566420119432389742971568117874827924761232639073523630119476891003745360213814120516679126806065692847900193709035440112917056256213113889855273904350387346555078816955472274257543592488300010597932720502776043852150849755003822410030675728406855130138474634817100533271539119728210296152384703867448392730201494150009158743279299251614521111111776164492735682030139828172826627215581984220252001753161776987432304290239889978674015486360786349331799805585985666456039087809896381068654636271049418556931952801383203896)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93546141169989519250101564348848227723181414436834]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 483 s31 19968 (Replay.Compact.unpack 483 19968 7526663060840126262941890115055399367504346018317653755590234209468143494405809027380152374172375344911403563346978119725968912623702872433921733813644281160510161217540216246044224715415783654059870631530056932589615297046967996444800588158195430496793924967065909507434978942011723084723397303232947445670221313317349162438161632984461895057170076971873158989013467960925450643053718069925624018088617724143106115240986019060698268055708371793951296672163474669078755884407133115464720510496927373345363380608607450062958150926711452872829319265841110225374101005374657524332945037072052810729593740971809042280149150360863295964162489291686253660561124368533198973026677642742556719050034221630632895532565025782186103619795149612528408964505283572533426939509001143592923157296029608889868262918428973970890474519519636141119829784714911550013522215890477440122542165024114223911073028365340259499036740891426317059700131142799016345789359830745186067439529675908985439168296866379483191854139450765401059314637331099950500673663602968333076230222616511949117202357501423769765833726934183008176899496417029641443529274040457213492616644539722509314058808629333877428190434092792855831248700262122248543952764563042680580903184743498156090818622776204559521519005364031269700973509976279229898585566778821706775654553341082263997897436450648100806878011395566297697784891134763343078801447893646798202523129782477673077639781501219996917035501803753160753999762207384460632822414049876228062407881119881872485884007923384868367435092083891297815469479919799027912919918958365030098557627145176506491259658724688176035899987139812261897885181482566993270079681445291535671748248480942315088388727525896154503546606195061852233280199578900939658416778039836516453419425057886777828913270369966499040633015491699966491414655174333514628691531070414333560674486336157414732097849933255578689871663467529499638466103432412988338655096960875987705284513212461769211427574842528898624051615447309250241224233651993591938059446591673845519739080321474238719431425954810307269662058932100284182169042194022986775537071194479890611809724489439637641506585692571680990513134955554744182056606551079986260794269341152657876202232299376737455649407808571331649913233733164569220842980321027093832940035514408312150022134505318251166161569708016872248475745471492019548645263073133163954806647348819929451074890871008830921557995302144434229122735561325516643185812493143193353213871719388331866372861555046293331722244461541629337980795589821680617137597265241454989104910029162233530768315792769941121276443062764933958385657384458684490609233001040298813140009651688505682296709839330247764876118210104582455562462334025768064672850341080667972363463670916770463184897261851465413338706558925183707840588056682641597409743036335455661804062313319647078064144117871928)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089291236088764652121400255460472828882835075971096846077008338223104000 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20450
  rw [show get s32 20450 = 115792089291236088764652121400255460472828882835075971096846077008338223104000 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have bit8 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 88 = false := by
    have eq : assign z 88 = true ↔ Seen z 23 1 := cell (x:=23) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089291236088764652121400255460472828882835075971096846077008338223104000 : Nat).testBit i → i=40 ∨ i=44 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=176 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=225 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089291236088764652121400255460472828882835075971096846077008338223104000 : Nat) < 2^k := lt_of_lt_of_le (show (115792089291236088764652121400255460472828882835075971096846077008338223104000 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089291236088764652121400255460472828882835075971096846077008338223104000 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=176 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=225 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
