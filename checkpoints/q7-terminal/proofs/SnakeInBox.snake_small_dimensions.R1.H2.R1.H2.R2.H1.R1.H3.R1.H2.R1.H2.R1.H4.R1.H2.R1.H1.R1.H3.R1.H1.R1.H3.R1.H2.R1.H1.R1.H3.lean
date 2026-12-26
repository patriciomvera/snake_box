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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 20342374440963))) (.fork (leaf 90719172731011) (.fork (leaf 1105927) (leaf 39033266823171)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110512261243017))) (.fork (leaf 41232558546947) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 81000834017453136196747268)) (.fork (leaf 95118293082253) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 25840603766799) (leaf 7600842263877932630150))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 45631141994499) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46732801122323) (leaf 29139004497941))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (leaf 99516339626131) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507029) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 32437673631771) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 87421711769747) (leaf 120407194837147)))) (.fork (.fork (leaf 120407194820755) (.fork (leaf 1286173) (leaf 18143888236565))) (.fork (.fork (leaf 51129237069845) (leaf 121506572230805)) (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 86440483642843358226989070)))) (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550765582) (leaf 122608365609119))) (.fork (.fork (leaf 8191075032088930599054) (leaf 1318945)) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342700049))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631641)))) (.fork (.fork (leaf 88521357631633) (.fork (leaf 88521357598865) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 94019318472835)) (.fork (leaf 8338730055520019054755) (leaf 1351717))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005875314855) (leaf 100617059360931)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 92919941079177) (leaf 97318121824393))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104984289445) (leaf 8560118005452542083208))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1400875) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 129204361732267)))) (.fork (.fork (leaf 6862972516324592599178) (.fork (leaf 130304007577771) (leaf 130304007577765))) (.fork (.fork (leaf 130304007577741) (leaf 8707709974640019669132)) (.fork (leaf 1433647) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 97318524526761) (leaf 132503030849709))) (.fork (.fork (leaf 132503030849705) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030800529) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827)))) (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))) (.fork (.fork (leaf 9002857885867424645268) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524816023577) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (.fork (leaf 35738222026805) (leaf 68723839311931)) (.fork (leaf 68723570860085) (leaf 35738221977629))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 1564735) (leaf 35738356244535))) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216672799) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751483038) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711)))) (.fork (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 15503777927))) (.fork (leaf 69521130762156212991049862) (.fork (leaf 48933703852103) (leaf 57730333745223)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7181393995) (.fork (leaf 817072465783336024931681452042) (leaf 13758980235))) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155)))) (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921869) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 53331750395977)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 8265082710607389065360) (leaf 63227757764691))) (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605361377491) (.fork (leaf 1744981) (leaf 102762974726248130400632900))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 121510330785989)))) (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (leaf 103971162662587912732344344) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909840411) (leaf 122610379350219)) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 9298167940976811344076)))) (.fork (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))) (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690018337) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (.fork (leaf 1876069) (leaf 57731139264549))) (.fork (.fork (leaf 59930430971941) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076771388835266596))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 61029942616135) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 66527500738633) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 136904835670185))) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (leaf 132507057873069) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192058031) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9445818464107210014928)))) (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896947))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))))) (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 2072701) (leaf 114852675792889672658419772))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460))) (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))) (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 3162371))) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3178765) (leaf 3457297)) (.fork (leaf 3178773) (leaf 3195157)))) (.fork (.fork (leaf 3277079) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3490073) (leaf 3244315)) (.fork (leaf 3277083) (leaf 3326235))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3440927))) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3178789)))) (.fork (.fork (leaf 3326247) (.fork (leaf 3244331) (leaf 3326251))) (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797))))) (.fork (.fork (.fork (leaf 3424565) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359031) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3162439))) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3490133) (.fork (leaf 3211609) (leaf 3277149))) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3293535)))) (.fork (.fork (leaf 3318163) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3178857))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3260781) (.fork (leaf 3244399) (leaf 3285391))) (.fork (leaf 3309935) (.fork (leaf 3482023) (leaf 3424627)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3506553) (leaf 3539321))))) (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3506559))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 90119))) (.fork (leaf 1138695) (.fork (leaf 1138823) (leaf 9663807495)))) (.fork (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))))) (.fork (.fork (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (leaf 12080701492) (.fork (leaf 12482723847) (leaf 12483354682)))) (.fork (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 647175))) (.fork (.fork (leaf 14227767303) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543)))) (.fork (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 14228217940) (leaf 15033524320))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16644137080))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 123154966773776) (leaf 125353990062096))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 102264782405656) (.fork (leaf 105563317338136) (leaf 10201194520)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 102265185058846))) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (leaf 131951999451166) (.fork (leaf 139648580960286) (leaf 95669054717996))) (.fork (.fork (leaf 98967589650476) (leaf 102266124582956)) (.fork (leaf 105564659515436) (leaf 11543371820))))) (.fork (.fork (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (leaf 138550008840236)))) (.fork (.fork (leaf 139649520484396) (.fork (leaf 98967723868206) (leaf 102266258800686))) (.fork (.fork (leaf 11677589550) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 105565196386356) (leaf 116560312827956)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 105565599039546))))) (.fork (.fork (.fork (leaf 12482895930) (.fork (leaf 123157785346106) (leaf 125356808634426))) (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (leaf 12885549120) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 125357211287616) (leaf 131954281152576)) (.fork (leaf 136352327729216) (leaf 138551351017536))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139650862661696) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676)))) (.fork (.fork (leaf 139653278580836) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 0 [26, 25, 31] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 43 1 (by decide)),(m.bitC 45 3 (by decide))⟩⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 53 3 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨(m.pairC 11 0 28 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464439813,43759407110,39464570887,43759538184,43759800329,81369497767947,362876690927628,50583172648975,59379265671184,182524567982097,94567933251602,94568470122515,376077273894932,19596021781,23354118166,27649085463,55572729881,57720213530,62015180827,57720410140,62015377437,62015639582,62013018143,195734815412257,230921334984738,459649822396451,477242008440868,512430675628070,512426378563623,28725579816,398961164933269543421546538,55033827371,63089512492,63086891053,34536232497912903700527,178141553659952,239718501879857,459650896138290,486040249208883,486039175204916,521223547293749,521227842523190,486039173369911,21745864761,25503961147,29798928445,208931102887998,477245766996031,490440443531328,477245765029953,208932176760898,204533591281731,208931637792836,490441517404229,244119770468422,525629111111751,543221297156168,512434432610377,525628572143690,244120844341323,239722258862156,244120305373261,525630184984654,552018464051279,31947657296,33021399121,33021464659,31945494612,22281818198,66311589976,67385331801,65774129242,65773604955,65772556380,67385397341,66311000158,66310475871,67384741985,67384217698,67383169123,60941766756,60940718181,56645750886,302267762492004626020765799,274910391472232,266113224183913,266113223659626,266113222611051,274909317206124,274909316681837,274909315633262,257312834621551,257308539654256,556419732115569,547622564827250,547622564302963,547622563254388,556418657849461,556418657325174,556418656276599,538822176313464,538817880297594,279308438048891,266113761120380,266113760596093,279307900653694,279307900129407,560817778692225,547623101763714,547623101239427,547623100190852,560817239724167,543220758712456,543216463745161,279309511921802,274910928015499,274910927491212,274910926442637,279308972953742,270508584964239,270504289996944,560818852565137,556420268658834,556420268134547,560818315169940,560818314645653,30507002302834934255472677865918616,379611858025047785011482778,3723878398533908715133967536284,35421892403824187412639,295012731564574974149791905,2416686261896018120986900336802,25962752021863400147132925538177187,3169281252668854065077653868710,27451673835331179581609,309522645737434884140306602,23909610725211147210925,2416152751,4026765489,6174249138,10469216435,36780085429,38390698167,40538181817,44833149115,7248122047,11543089345,37853958339,38390829253,41612054727,45907022025,129756600832202,116561923903691,116561923379404,402469848453325,398071264547022,398071264022735,402469311058128,402469310533841,31289353326164871090386,33650536567599693697235,394124871286943072905269460,33945864629959086248149,191337842970838,186939257491671,472847183614168,481643276636377,468448598135002,481643813507291,508035851194588,516831944216797,503637265715422,25962752060549764262585005237047520,2476167837747515523381427867875,110874169572,86178107621,37635807919851809476841,3109852885197285618142229631210,93181881081063554290827707446968378520659747344621,257527913381994995692802287,2079954478262363281442927644912,111947714801,86177911027,111947911412,110876397813,295010370093067964573847798,461828554846805744978694392,473913975381508598435877113,494455678061052546466844923,2535607095586705494856107430140,2525699944067294602927847411966,2416735834053376898483818205439,295012731600610359648588033,113021456642,116243075331,2416744296976998214624686018823,291385511383846930658562315,36750364204313750999309,85080409585223917500413821525277937934,278084965896596592349352208,291386101679666085457367314,102286266645,113023684886,110874038552,297423793991242605182685466,28042366043830084112668,229723062631056051436032285,102284431648,3773395991840173693419877044513,696981374102783336584288512231770890440994,696979375635865440794415236090395668844837,484784271504135513069195559,102285480233,37783490022612003590444,295004909280271238586569007,308304126367774272855937328,2525627403204806843238224007473,162185370026511246986551563982979010866,113022505267,27747218134252147839285,37783417958417406103863,3783299521305122794240196153656,8600633083084024076584563507335485,308303240906006947791933760,2466236504464184582819367489858,470287788290532664729211204,470277161668759962972721478,67797605706495997883648211980384342346,309522645683378482124132683,309522645683402684265075020,27009186215327559356749,3723877189608053071708579172687,170161387157184808187556202357419348311,461828407236833154376339800,3763492480381354750471275680089,111948763482,301056475002715806500065628,3050424501049752422387882791261,37783526058004213338463,111950074214,102284038503,309522645737421677652578666,20771653668229170118764887961440619,301050276302176920407773548,4169529558678970041954773569902,114095001967,295012731672674566863458672,3723878399419406515654096589169,10385831768338971542009828030419315,270832000265732524266361206,309522645665377284733538679,2079960525695456527984223687032,2377066133794935306396789117307,2466266734841771506305476989311,297430878405763610013012352,3050428136091370625695795515777,2535609513438380695724521132419,2436495720376259463441191571844,2466273982050450724810612576645,308303240906033336071000454,37634654943360616010120,2535609513438380711117683921289,696981374102783336584288512231770889916811,3763492480381408740881655828876,302266581756288516842918285,304684728327017044555895183,37488324078818037895572,307100217846256132972482966,309522645611314291016176023,37193104116044647141788,301058836456188620449812894,24989077542822864908519858592584095,70456386216624323759461067773664432547,372358007887384040822149541,2535602259293131199580342620582,115170382247,2436495720376259463445487063464,461828554846790351815905706,59818018515166774244110451217749119406,30992789678531565930422283925426607,3783299521305122794244491121072,30506011840789780536677421177147826,479948568225676996370370996,301058541254246842370396599,3733781910583041524623105069497,70452816175774495827795735522111001020,297423793991242607867564478,101210689983,479958604479581744309408193,70457359891139638563532955323616924100,110873776581,696975387951878086046353748768250269405638,115168022983,3060294170850303987673679401417,3733781910583005487027845075402,30830520495764186410572067213316556,116242682317,3773381483992360453135567294926,308312981777792938081489359,2535607095586705433272448356816,691534197451419366315262964140858274222547,3723877189608053071699988222420,101209379285,276871759909884336914338263,3723878398533908688737902825945,116242878938,309522350535497500080345563,3763492480676610742045980365276,3783299521305122741453168021983,2416716485631858351272060948961,3773381488715303467134850044388,5709671416650001142840271284790201343992959464,85080734083956028483959120700346536426,25962752021863695313052498836361707,24989077542822864962569651996103148,25962752060549764298616000473764334,253892933046530587658666959617190629871,102821302768,213351479155282403686396023352931914232,3763492480381300654491941310970,3179184782133911252293593731579,374776154674522877107835389,301050571432067701251183103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 596959271792814757846944655191489380660616971399423823782032282252757643012138291615589574639182587105590134907591389921215922377839998606587220056343648044672634889519741504134819326664373735331380614710391753096046255752941558719706564312140317129981823907893122666987923623607907965023394056389515644704305254945048421263196573157944729274636126193419499752417534154202297274224165454005256380761918257206431172230290159842510629450489141486777372443714606488092859201301770704757464075880752544346448382176867042667655721158504542683769238326626263792601348622171565001609810384821512769078104263989913820578845377992005924983957366086240878751001588273357670669463938003419685378720779206250139380366209504848044178389363719110437117447348165328446872127460922050113189133521085135946783760903395158196747281897166840407386099375158047825157564136469393985133848788372834521533054388796388516107721646754841102572621890087082631453834239496122283681651770703713207689740728232893199684187762225969457591622812436109191361251836332633257561432954392155428442643434804154604776076580403338270718857047896199291588802265086787966337882359884626857410902468415169787658758426507981533776493261810963593891954498354676342696282898069796635686675397603095816092274395485294285951114515599316215693725625833424495091398225392610734685703818527683717730306248570203531797903520312760256995170027401222192171862844409424911824438599431427859619428393220290915562009914505507333687365180962258708196726733732199555876602608016285828428125176686186201880050070290906382244502738261348136698451719817799125174713768575768306708033965057087240871614797219146101267833767176070656126991219608695525322601070045348500194166451462959641491754250192072925818715928247687449404192852492112119168773949760848120690064820119898521433144486443823126042458679158353405915823364486629199054084498282059621769890131097092073408165200922078135330906695899869334328436271872365147245906174905502619738400657787538305830507316719495698360691192324962364150821947664664700338999269619780744230519138425287973802636132459668311489883306921464135889165355261553650057605588587470722254893600422335575285478418965808822121253002057714751633085207342598119808289859252466570366598832783452022510586685995044712887325093153754360121646958675880223154283174172949702023086024505942450768221430495175270121802393671351887383757839498612557281055359154671108512501874095860409418088040601168671620168283849281748462128101909863133675047537552111723206123253143995289422492995307795923025471865473113379133990340683894006901219882904811607201672060005660124870156503726509766231888377574206060966731652023552795113076077265862813602433178798777703105675343126916288094763720025906177647341877504206091764023746289064915741374453593594415247060937229162023325882569318880930357227992708983524022754565365139938520063627895160563597784039820180167725012193283196756508966248825974112709362194561989408745172138984783942924572256551698894443419401462424132592921626152533848486329390190756155884899587610782047868247048613876588460900679261169908431477714289202445330402346753069922519849640433420234794773180038894073696435419332750512225410247967200210164575360833677068541711263472486760204228420330812304339184108121030880689481992071315770830692751283038642018753649868972609993964622094513235508631545435556871603075364827715988035271075504804924737736762892518164544087747114748170268232462655218792909316564849277896759534335584183549616215670916213152630797525636967766740577465670919647259690206917815589840960600424016915722975817093699964172278982268385220336216100980849898161149899129148461888105182003326152467695865300104934858066525343329263293402258395559185861055035254903727452647042466748246145115122408257323041477617488926268183449519595352083929529742993689812704910367378195374902279242667437759666684540327445076912081635148993047056902499803935377549835733766611066192772026796829217123765475437776133482928335438750625086036283026078491035740912917148037686813584598099522159424021323610623646675846503963180632842287035424439551416396258651393742320387612186854603613599864234169042895616162350825431586429057753407063007277344620546)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36749337333016075899392,67798417171261757632956485501488140805,257528946742000473762337287,3050424501787622185336264856072,114094019081,113020539402,86176993803,110873252364,1822468994867658184605565194770,2357267557714277040480393302547,30550997106264192193044,372366714822651027402134037,309522645737434884140306966,67797605706496000835523644320311874077,305895129976429694563029535,10973278924680788437394339401502619240051905058,34831632655246777520676,3050424501049698372594478256678,111949287975,2466271563903663596975080739368,696981374102783355927101626065837685215786,83086648750900355681845256572353122860,84415795448678549124482310457865507378,3723878399124258614864468775477,9317956058027188911068416241286539404453251273538647953981,32470161148251430588991,84415795448678549124518348053125009991,454574999821002989960434249,379620269776376397172642378,3783299521304906568672933286475,304674690433802035743035981,116241961551,2436495720376259463439580762705,23909826915584906826323,28337117550869238256213,33649779844097590301271,35420667275173707649625,36601258895891119215195,23909718829193849737824,33059484033738884518498,4540129834176254569,32321614270791040504427,85080896432399606458278514808098427501,83086648750900355681845256565642007151,25962752021863695313034906650055280,2436488466673677744489534001777,37191554706249824998003,3773395996563116707419159270004,32026394321216353145462,37486702611429177889400,470287197922664710911758970,459410703171527897864082044,165507547441335298725560442391335670399,168831428945128099163025410677594788481,168831428945128091341551880229216457346,159526751795472828349849865505585107587,51227280873334923593808060960688982232050330382484927673668228,20203726376565979210936917901578885,20690504207053619301111651932443270,18661936430518080918324353435046535,160190878965997854261592400280572793480,168830130712437795253292527364806677129,152878826756465126788980061264833548939,11419337368175203224993980606813959839181836940,165508358896220501257111619459769307789,165507547441378821235946420135188107919,3763492480381408751883483222673,20203716526246517828588604154876562,27451890065298370400916,309522645737445879256584853,36750039967126250623638,31436639013189729227415,340930363327552033328272024,442483380261475680100225689,423138205676134613663027867,285340291935918021595533980,308308554216915279507526301,2505817944724565500779637281438,257528946796054668970463903,295005647186089374683271840,308303240906033340366492321,279289906697023172663087778,1312283015875466474278001863373545985675950,1267801729533547841065361478319,3763491271455336935668464652976,3723878398533908715125376586417,35049271596843900279592537636475570,696981374102595161235098419262847787504307,493256788495342665231176372,493257378863210619048628917,115168219830,475123491568991181428036281,484794898125908214825685692,108727866045,109799379646,18986494603093468055781002414789311,18986494603093468055763410228744896,18986494603093468055732623903167169,18986494603093468055798594600833730,18986494603093468055750216089211587,18986494603093468055754614135722692,18986494603093468091840585759331013,18986494603093468055686426159977158,18986494603093468055737021949678279,155537363788541690313012014977444156104,155537363788541691051079936309967852233,155538175223607762957710937759963026122,168830941959287409326839213886344139468,155537363788552571826178325744790672078,155537363788545318271260637968131822287,155537850705054104530984154602868708048,19473430906835082790101627644023505,164843257971932661708127779511363572434,155537363788559825381096013521449521876,18986494603093468109854984268813013,155537363788541690312903928586387067606,30255578934535570723543,34682797512225863111384,1753133473663303790264629727963,309522645737428285192540893,37783417951811477476063,1361289658968427483036566441170295546319587,1198451700629332496592531133159,2416677798529620899475105157865,1252372047917108994433090278656543343121132,117650795857939996959388918710585922288,18661936430518080918396921202479861,140912529173091268555250629642707931895,308303093296032159240262395,3819512132756706047,2416735833167861145145346495232,2525695107773648276458404778757,308312981777792936201655047,30831778316589461103425851427263242,85506945451690817239346374443758128304152233120523,249913038346299138246847887147439756046,696981374102832883205835612903788915725074,34683139858365310702356,35569592490168375710486,10527225895790609965280300297423476542821241624,2179039251643550627919248626457,14361649609211812468997256729989917,14686237497185321887849902981387039,89162127081310109676536347120563654194968263004960,748379096923576192687377272839986581752546307891139362,2436488466673677744489534296867,270827721143586542874301222,290175256731989884867220265,696981374102783355927101626065837685740330,19797929666752836502499743209001773,252563705030938630862823896467777950511,980130867122443178711660867282722356597554,37191933081186291553076,36306615475246240863030,37783490024808610927416,3109858921414632362678089487162,26043881727984345999176293940335424,593522905270037535316515603550956085777217,31560479239759029987970100188418883,26043881727981984815934859117728585,2753286254460964184187057279826,766335836523033389012034377716386921684179509864436571,1125473186273193690495435806302118689965776031868654431,9612937585880030404177053209725538007038655396531092525930,117291216067217618419757989511375169434893341102974,1372178694628599452742712001310506496693120,618735427528740226835340080152481718873680600147093658484227576709,18905473915491576683649516791272327,4107742508908417928,2436553755900015493231129432969,11419293828651806548429216058560207308897784731,2436495720228595432264582239149,28337495925805704811439,295012731672674566862410673,1372146124404685109146918057393562936382387,263883642161099218228120454721857393589,114321883712410851132480703173998285751,2337507670653596706381431477177,85080409585200949090504828480282989506,25714074046472524071795490786079120120210747569645338076582899,25714074064432917826759427939067941878675459234087262133097461,5709671415984413272346382717303504695588754422,102809329047877897322924167049716773541430494740095576963220068456491873689841665718451523312191214591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 112511321642600118743180205153090320794912779020077564490143361850977830041838261843914008039506581972055123000151616913077075656003765428783713487871887839867315078470654250772131389764110779403133476143902417794779726469600735014661580900382837734237116299296474345235684676392998540058879161052115958548731728578313231958875656943153194996413384410323230663738704693896555740213209990727691070906358184809166189860881348614347781487510829008740647588812731356483496743968742385594127406978688125270960719477570379858505940159762187624128091053016935967337328882097698166507787542153669415301954045959201125232590389049496336404937226590607103453036211562135795264268031526705495987130813162605943156892314034522124257916430743031980172151101564361235643030776459577484018178333616892920258697937742227116651514286922477805260063159819469577298983066436653906889377720116234170083458797219429151750731314760772559716174809404387262478087907016123938814112359462748575042657866780335740824959845985670576481819814162361881138753238281631794520154607316244402213734912495798172942058306952751017032237572879184190867970521762208891179930917188904819370455216788780263513030769479271935946750899009732984064197187672391507237156903269537873790076905303931920404114774619948163274160285724293569602082135405390519303032583703346603689982774556490241756185365457153163409931224306579294867127472193491982804444578040639063690196023912647296683209461252207622339009063507876638205186419734138359102093386224820259288871121581345359419977482255679117456037696762054119085606125996697301184069716629687821063692295507028344450017327026537297886061400809848763432666417611644156964151336191215385577713228086650854412202148052617722626713750694116405845457564235872000400059463232722788791574010516406823287640701036292400514149607684337183665124275755978873811149683699302319576100933164165808708572335863493966366754383219034236244997139428970846523774035571275508931953842755127910289535932888051557506919330916232218353353658147520900060230752828367398355885021681200503028153516846487196177131425203576019901178000309150080241171656353584615244480146131688309951177269633990444689862248963575616872280440748139314188644989308636533730590869655324395809074912500092817785124620047458565523848007826784018854511542160125880006762641789135866599569430844217403770460307284652212772070103854412214825794178429833186880268702437777799974790375842075783773347737862270136703755123179381255593109183330979313598292552166441519491397744897333652948078342408509098651383288202067067842854692992051656656718860658747646549750750115394126828307336677033060852333440365978863967577984193638400390183248755418252023741616093801760615795752013536873629547248426599296328980481918613875988005552018193034367124642003003887564411126236144698715996908476808215665434611472985691137990352196392805973340005020899858308396831634334572012720791181851013233933567609644680410264190779861496544239688424316637120936188197489370568207391462673940309696009855842847430355267197572489098393764407260533526002868288605589537630867895325000725893857597899036036979250042882852361728239873749493513231130179346347996946792041874245686399497612587063872051425694411194365306720389450344219310198249012959702709395524672758997764350166283916559749628191278009846885353818202588255873526236081039148892404123393191687208334427291272603810038213034971014233309035013917394250370422800278089805292469660777545031802395519821410065815211487093047293848446044123024742212082933376448876741084471786828868818819223449004323824493424016068373622196616107287675751646004)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [9724235705855371773269136866891257670236771398,37192671561571062813769,27451889966313866499151,76332696027358731559641257202510552594109107528916596548768866,2436495720228595419067758449783,10973235362552969805458440001010125646918456526,291377246251610991758808309,290163449374439493765731574,718440598670787460378778805241983524611180417218712830,230931840426270136929817881,28189921929233952085288,28272950381411705061738338560958363156922327564030176780130084405814498753,24989077512599129068293971209983426,526608466773697109830385058288239214763417913106113418122371667398,9768276328488901184323654626763099098084152776,14273696626683622667622792939969873572389164491,11240866086332973485595218083637093209539483086,15543115097330676102303498739152486176946939281928953848726904777807029714941291468280,11240795269709461035917093447511643524397209084,555397985947615214664174516283795818288637,307093281816434620482590207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 954839620091953495696553329427434677436120950432983513283449185575424358762940009857955712656540126370013875409444925817608326656301988823337912056768653514039491368820847398652735239972178405667459270429424641857974488719386582959116022007228280837423154775063338276075127107794830448126708920231923559406997934645200852342769512329174879043641941187134920346701250342120771201583719868608571345910443173147270282055164679480683799408885114333951985298481937219421579660067939149691317180699559100781943367803367459568872436219724593014101143956833301904356895692499872071123631039635837989682549249770399211835968617218047872931191221380544415347527733448499151089205921203641177969149123959885662136727766896837098568869586019001690143267566090794497835785844672620502045653881084648308165191320095350937031047767197978091418855538507326878104829845326899400396488532461323513638860740104121914052481456713314717795377826939150143046638521086124116955511825440081255733174574908718685324564948677872686965981459968482145545328492286842836476431498920329833370581274691852052903257807828055833307567538860377154812522152587447600060756720458353003282731301561176215710491991412913958170436247396622902182527269374646230177077114327764844912029565897963049308961410294117826690732834592109965820188187948369880282275274177668901492563191635430470543785482449617206628537993668905043281675381282760116498833591439683899696596286512766435348339666786801980881906815123543693424705452444322718689230524642170474876700384003782059598889232148809573276393581444826905772366050780165947532974003422733919306606066339844870914120775099867004107665328650574096750357175054554295954181467038224283390670878065782714137943420745104236974874100881349215090248887030410317485948194258266646527422661373119382625414623190235769270557751059046252076636176548335203138305792057229647788727155908324542323487189440155238610608003660159666882745752067827182966096613707192155054696210045344243113566652088954734648841707981457429692593776146178250861974065198838382000702400358540712228580792633928984196618376411852717870716362556999562744784383763297693742154254727704260663901908894794180383082740788264364623894119973085874179734483852450441949458551320366029485751460974316744288383747842852322903277959176604021405984775324860137944099786484114081615751718811097573579710497357070724219601551660241771830203151501134566608212777420540533302608246563157730392530868598404579318229302289753921696854663795337309301452964584949881794808208738023527326308627288917650596224816424753800624948750886744166092355050450941041701886781253748169625902588855562745148727973665554561618633543748157267872638142016844540971633673451518095047195075365991021425394896430146857872704430765535194374690851353464972630411324593204108909221185936454222789174462166539730978105454100444974411184582249902546746114343134406712206618531725837392195111016939755994391264283389361813315793193772)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [628608254103506612568437919512816461300472569293975172124856489671,421299791059036461562160747106321932363873134527734464321118541520,2535609511666376301565629470420,13955308070362652726132898336478933,3109856503562993133419739551446,35568511494295473493739,27156489905753658496750,1383061748195031580614631116471180713727728,11374724999378577234473430542594338149419587318,3050424501049752422387882268413,290175255597023407560464126,301058541308287839143499520,168830130712441422030751371252330796801,119644881240532614588789716669632485125,2436487257009826217531498338055,11419337388782861618384125185491155101939013386,4050661917871631396599383660300,3050424501049698372587767830285,18243686561005654557808087485114705637470836498,6253330181809951538822993963475525807485200320279824701203,811318242742929391389610644408933102917396,309521760167550372834744086,3423140386208716568,3763488853161210035830299432734,94767126305,304676020545159103629891365,23204334450932379557535878146889511,257528946742000473762338601,3723877189608053051911195858731,2456300343153096226788343453488,85080895838114635599865756829499791154,301058836456188616423282483,3050435381382074904257051629364,309522350535493102033835829,28558900518836120726619945607927606,11062149749338311521380427628592573527029585720,117650390140414819245297914762187118394,44214974365898902536844484252674918008472383723325,309521760131583148199024448,4120019202840080170391631828801,11107110622449090978172581884577600377812555587,3050387024349290319090063021892,1393962083753946891326900501754916222932807,170161387157107430293318126471625447245,2466271568626570575564973414222,302264220284781517201020751,1393966071681323161318339258263464079398738,307102579966384845935351637,20203587744206540722950937645553495,165506168178061128526273360783090259803,93547390294838224861409713862895183323278158993253,630274048386891338086205759363072087956803476134766221748678629241,35049241881443712377145271124760442,2377054044537694143155753457531,25533338594227804313469,295005647204103770776639358,74445774203715786664649797383481399173,33797732162838648166286,227304768017763046341253008,3723878398533872664338930374546,67797524626382444011397843746247808916,459410703171492704633395094,10884010601695469619219766202127831188226054042,6106198640188461004462598689810304603938766658778170791840,223678285760878498477250465,36601078573765005842339,1822468997524277513190264510373,120309495268144098310461731979100821417,295005647150023189973276587,37634654943364911503276,1677071026637774456877597154626454841759662,85080734083975374691255843334925359023,299849023337181873363261360,30506001937269170547213320898516913,227305210955804592599898035,247857539806734889492551605,27585225980556892053241351174395830,227305210955813388692920248,1862054061462415769924861597626,1377620552501622276920681876071722947844028,270827720891334403118471102,37193104116061560674242,37488324131611509561290,307104350061043847020550092,154873723475100703178535578282120058829,307104349556640688754137039,18905483822638668425572986903730129,160191203375568058385584145617068103634,37783417916627104864211,37783417958408547637204,169496124033038837998383180011678341078,20528145930086162552370658681427927,117650390140403938175051620151232698328,1339511587485447807293653316104870029563865,276876482798848542256011226,295004614078322860752017371,459410703171527889005483998,1393962082617824952856325800859192954066911,259946208121428378947196898,279289021235282238562310115,1393962083347991698587785936121294000363496,454574999820965605759784937,2990941722028486155076035450858,10304702164990592434862950156376043,20608176124192823071773857920718828,10385831800987052239343518724790253,15091123008167146522075523541243886,85080734143412215417198796830121138159,59819560017913150879960194246011721714,14317775398827192630992840816747663542198671347,1248192555934793988723529972610682611881254232887859188,696981374102595161235098419262841076455418,217632031421548735164192763,307102578254860852318476284,307104351141907755173976062,304676758396687728357283839]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 20313441424725973117931224065663132425978831417633502855385490284908206103139136883975016902131323819179290094996175459556635091053272479862203177981510274587325476883139882265221680736225313534387865527227826449044112210840251994525039186407625041786016848148678153794858994101519846256652968453614490787140804746310906780180717113522631583971242627357479601375445649917923377152033461047066266875369001807576717627676826435152361975260129128339978773995811069557529613963867265821990346931204257231982608636158627425019357880669851922266893106499051096908987057446434610486897092096932647117592028025715684421275675705781623419543067165248327357618775376961103178574570835397535766273425254143174813020213169624242811377320490378357630054726889405952352070948725701198088559455810550302014018062130058693061940545112010355818742714609390380504405843975413440448810056801036460875726970043819871710915602461925635993626171083204295062174705591991515402716792792891634466548643159798372872547900003275913125613162423726492539305677320881737628419081387749802928690668157629053046459098450853011477506772327522960692870967591703232981206191023117821393832541536363766618095282334163435652771458466504501797227718471519084968176379860094588722491029495611222850246896195908086293414972392994193221388647889997097541064078761968376197338168979435645892160102811358913580974474829622724410554216604664759304108688942008414921216591318088792165310107157005497641310710100635750785524314770718853750457985749599872702252594261010959844749331968116992155774346656002588245395825902825559207248863530267183992200965151401121321542613010049918208032564423152666073874833811719388934905278017485766280573620902880549321767152428025956965448066243491295822440875999107501395058122808590116535194406428951700844118916892455886610920188762240464185033874391222165144176904579654020383054177662783078571002158565620071061507083486364725483223105572073214803065172741866279566979474204597596765769285019899304297929405295269281519562354443849239265627089782113120747495749061721876120820934882372858851842387798819739378326153513948201733678818996961744575365653330346193093109252511925849103955121056182799072798739789959263661651141071299909844487410236447245652176437219073405236820318561382424840269774893805542983563948953745166300169391256022942464442707356589171183056953770843708738799160696848821106044951644345815695810820005251072270015579767860604700032291161484129032235634734215711950315528611711436502973853344230602297943602589995323424849534405760378018532282998946251452076211324936042712931714796776736869922312342238041449567314415003115968780475638933646736099637761398628513077762870020336213310034324911149503181846494906485785970093410787362013493054756172537425587309222587478061394094239319351958142603106847957492161524790523742007703568311962309788958475510659415211155946634105808952994027853481673286098641207024672181718702018373008246348121438914748473275313220117645454745992786483786101386015426264579042011658904165915326854561375938687975221233540764996371110603064531676716443531723857702095537442333527293086760099677534720925069803574718437518673271620983451800797342128522301811833253083902312028361589103505788538041171415605209752222402132078935231104148007755293539268399882356567772097355077553103686997986119614857566)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [307103760846097396468324352,152215024064888141708359145388519069697,168831428945131725940484254565118908420,139587679539010991618061380283449617961382667720709,309521759915322405422929927,25962752021863695295038106232690701,379621450422038109479049235,290170534041230249865811989,299841940598147285410945057,296213834703536110908839971,10437935782769945087269138254705745279317317669,253901135869125508853241899,2525695107773648283055474546732,309522645611314299606603821,2505855422014891020492617422903,2535609513438380704520614156347,308308849382854663074551869,227304768017760847317997630,309522645737445878182713408,1312286338539837413951525400716745089882178,25962752096817538851017276697385029,309522645737434879845341254,3050424501787622185336264333384,36601799402618561009740,22433835080338885351512,290175255597014609049983065,2047303563141056075351601885639641086564445,308312981777786339131889760,291385954105731089848113254,2832519253416520878227651762280,309522645665377289028507753,2535609513290770771524779251818,11419337374159325423789685416452839518198175859,1355839819723004738437859072132295505090681,297422760703314519340652667,1393962083591380613831605981208661015795839,11285336877724755131195380068606488934431987840,85078462147038648756967722251363063939,1822452069906255648387078723717,11107110614473560575834875752596802549625264263,494463942418609938515957896,279289021235262444668557504,5575714469711282958077487133995394173210138821,6277847114385226039623534990124968407384315930087272093894,2505817944576991548189960870087,301050276284162521898817736,4238861446611476676781947230409,93547479530524013749580752882054672846977561401552,77050190033,85080734143383198392956350007671036114,85080896392756504340539633194451146975,227304768089831635495459041,3763492480380958365525756188898,3763488853161210035821708482787,4278471909355921905637561997541,309522350535468915193944294,26123634288023243692263,309522350427345129734838505,11107039825768785579507724607044236336352860397,1862070986719092325310701672686,168166896057047664570065725225881180400,93547390294835566243158867201936012317577977403642,2693850619857224027070871640316,2505855422015125207673240852733,301050571432061099081242878,3723878398533872686337485445376,7895383998245362770951219963704439820607691009,7895383998245768419143292997112918765633411330,3783299521305122741461758974212,2466271568626570575566047320325,11419359170177414538004556209442506186612414734,77467482162536099703443882869383908775837024000275,1377627864553960510680213450401419420375317,3783299521305104727055732283671,64678985713623356609163115446198651269538157566232,258549206799995861961948041088734468377,266524574774705357199370883450416535834,271176872759952571905128206998053460251,266524574774705366349964882287072254236,261207662791565702858349654045950875933,7871426948138884928153356566407504325205944430898362652959,83765986090261628637935842099860847654257247284140767782836512,64678985713626015389673243772074464125331437656353,2226925459520266478412134318552680075827490,1224313083002217353609796702594426099200049709431593252,64678985713626016363347759085402508239025415067943,64678985713623356528083001890850553324200572098857,35557648480342223348269357638907668735864339715264686573426986,290168910709783553533024556,10437712544908361819303872951930555970538182957,299840317266700586930936111,290170533230531739405818160,308303093241988962637879601,4327362728334028638566566549330038471723605240261709727825736038029626,2525695102903041231291102730557,51428270755448964605450095268115887363448755792296314408409515,1383023194335300045155510359189676168485296,85080896392745624008163101531878463924,28558900526089675608296524681812416,2109703727635435256167126374856,164842446616102005132628977885848902136,421299991877252136628325965702452437951620085098129612489258047994,3451289535266647253621061364101410307915220392622100428303209933969916,2416686261453242200233012402685,757360024128151773591001130985679344790320978236676607]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26256966201328012475780225442156040109770206028897363994869330771351396446614573391023683089484406289610039376855640274378421701974826122945353531687510399781850656480416988041038784754615085642731358575893395553389311005774567685125161226641076949040830805507569391870421336493452162474177317945554911052405344553332570242114393824214400489189057205195722572396005391256262558423836250600985371082281340173426643875854024387680072179991769819633725451787663528281764823477421519459359588064562111439524391029533990783500755057969960542027152713660212051737707275209926282142457595308559838001793266536756502501076923183783948689304896853290374593647928163842405647215642281883253945045524536372221959132234532826481107153656491788023572732994705334969976527813566072988521002821833251054713053686127534266936374706633044986457011836902490083721804805964868041711926842293976602929131671493752462079118505588101734081695782572516975321097329429726038702712329700895578911355098906103306905214703303598383935249439172678347305384979046650248236832530753133052057182360364214827152432177779457539623562870680873638208477322442024250829003411435682865243916202356798359230965446417684710329611436946905566738117141350442308119282612203998467441615134266316727758947018192556973213624343338071494487883324154941616330934515925319292821005420589384319634289267092678868091905299104115957669420622108525048970895641349420119502749115015382997471845362553125438760052448661694037116466695730883233499326936338326894108511027830522242398456577111915687023258165178886339589347750384743560976041772233415773735835658869652052681426833765547291295403326656668865447984431961165603172198272756147546387915962368668180050653192800966873124578660053466816570421289317191454481394422084092114570307581739350577544654041482691619906128420307153359016188266540717416503465034183807475245258948521594567370654988862179548432001838317726001366717033887588873787290340190636246279960874318127852339628545356357753806196658938561672996172573960410086537401623616196168120401193410290431028363519352193283036821661719902449165763061762761907993292624701622704170226679783644983217509494947261807634090554699138557181507650875293342206025938332578990275104537126458240395963892120002401421687808626812899032863972960959747735377837477936745940816033993540452457831057692424007341063095405269879413184462331733699265187601760428731233210679692694654555591554581352951973264645633372756192239868336486007982556413769621341216235143946823602273821708607156976873738372680223306089943965964592719379163319440130743765967655745934067989109344339624239711387649567608930886783702317113057678373021570904795426138617398712555214821188887437301488150542071378277155305893225423994396434250742391709811506415859699996697328658377396140289450152383719846038318739804386465662878199966264406622030354201441991209439700045575146206922035238403931445022304202507037610347103540143152824899814773522794941875184468471132723113582585690562372948327582138283688453465412653807589352234203060646421498165280364516390038565913133157098627950689559117271639338373912266431152920239129470513918791281980998841082161268244067841375249438689965071920226380490878790022385508341656356830777330020610106686897474294219002755132428381810496569629694293711607389815568117460915674771936165652542041661251346276986530113373548056201454421502)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723877189608089100496201882120,6277859089929642329042046751118487685197891072898616400481,7895383998244875973308855106326006633433537125,4040782583748739252703300098663,64482729559151187123687715682249836816179882687806837505596015,2535609513881012426525422099061,1822468996195931855299094813302,1682441102953482770619957652218176937106046,27156904261108635736704,4583482221671886129886427525851845930308872094364481564285765352036998,304684728327017046973356679,64678985713626015876599643995294025402536833194633,227305210955793597484276362,745385575481180423441029087989816993476249647677053586,162181394238419629127101290821112044181,696981374102545643634264981916586035649175,4233218477703953811666671689199490141435498313642956461625774702795428,301050276284162520556804774,37635645818847963880112,33059303885337755949818,1388511579651107705839993499528562818423554,11419370059208450429576545081896892115577084689,304685908125993219816987411,304685907621590061551491861,304675872592813963555412759,227305063381841007807863591,36749301304219057396524,1372143465705225389869816868678917529672505,301050276284162521898294074,11107077915461050817354047946872401346491194258,51427902905631129854629908448981003852830931007575822628690850,2456268906358843221427883908004,5709671416650406791040807536913847425306729383,18094048757777163173572500498160552,8029232063467054579441554820313718881254775722,6106156730896207884812995982869424744393391467553015339953,252571494337902819915676777259990653875,4107749086650342327,117650390170133842669010448951601929144,37487135018548069374906,529850251635150134489173717233286703555011439952599995,4107678717906164669,307094609675629017053273023,33059159596418252708800,31436548886215157980103,1862084288445315304944275397580,10750244244123223187515678942615401353931267023,3486222926243858164775181655000,696981373615767788967370575634326090685403,506850961303390847831227464792446490278497043743225282881652988892,35557648471358007274529520059295983126004386678209518789401568,506850961303402818991005015961675426948319552068837929280942054371,35557648480342223348269357638745399551887591780034062445648868,20122368936631224314107737525558245,164844231586989370251022791634277112811,257528356446190115055901676,297422760919513692418055150,15057344080230879596166041942833591835012336917164757674628747137557628049146336025591,20690553704102271011159837964639228,37783526016212301487102,170161386622324588648271389096410487807]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 448449447016156961272652908183400744373852249462266194621784820634920895531955092092429707961215744559117376487168321704409960234978586517336303786221246630652577139592286402761768423958582678548756945083712106084104278872175298697849171498295531361558544551886266240538222899651958595283318715150215921766806754404375109995606644778496983872558124528059245553546166599833940445597661214001259044216301739356124957281994969304898652557049380568834915319527131755161254316340986542781601189970203382342150995207414273491283507495576036276385771607353606536279103809231664141450637182578310357151668154950759577088494519132497672400637546061908352897492403710896023187454563615546697067219225056273208599207644135353147993960082869806299380483861033994315747084433147919601164627397776419413016802936356112826781791702591463165564825649386317209738788933837017792728919227380069222475930527161454901053608512449135682651110695413411009084185179154052685485313011958643133796805211153069570389654485684931253314025261769789393610481293627333731263749004590503631504821136481845460743013364726732033542351773038368977562025905457326661561735648863191177247775668705925801366374707651059243606854563798553565312982758062372670617146806685446861421461763286891961369647681132100920150937051229814645919287676993860464887678816591995655041021123229964437903260737044786303512357466131159792160412475507118176575983124759785382556978263397745706948782946614783452164006276237261850670834475617581571270780221031950016965238981402852461805540405271178891778921462687756058510205566173329456621064057150715965154792789239059438414785583256117040823797689273566696930512564916158386483864843247581328183115636793938413315346549282805031908207220802017967650130359195528915633977948652037414101115837300052675367762983557618393935786526774130927998360148284124752060837425151908918865433888300337481829498869884679006687097992859061694849837412236426185471220173072188610851865984128000214433740132946258438539983178437405934515739060546641574882417786329244679252581886264147537267636422111714248685327165852470308416714295190582549831734228709548286383331291294366496389178254995340784588666125405708124897425297208442016518172908971744595663074604582800418028158657749773675106989112096036161391438153234006559279345645046597217648774196598748428295875838472043721377136580196297961969719456595926587610168420563926741227092471420226570280959689635002970257818462230570322996577190174161581020542730228289580403431884933868110547828696303533687332065872269364330864825916683027651447368634792392868273293238574126909312189694926203509572287270002125195770751607668769762145300763524955618873447712545919258140985016502168178693999738085049940746791021712023480839530391177196678262316551773102242729380620050953859904529048321042719898227992368716186920704046911763234415729307647859036799644371313956066730730227538644970287543247803094420361206383770898624091100451509664168801379803853597046036792508854175429633744055956520446727995337165101370340397770786351920357199289129308868169404941813019654746686024)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6277808201902704834861230902751051271441603741730901203968,37635303532075701672963,61871455237231789427612916987509207371808885607195650199591940,1393962082617993304238006995423081449004038,6277859085544289988731793832828054829754681376193591516167,6277859091756519375705675398873093726093244847468532079624,6277859087372014463712966644262039227944395788500734450697,6277859089564266919709321021567566477018820317984633265162,31731696813386354170891,51428221628783573468012180513011587141056677753591788792585228,305885979562621037255629837,305885979562621032960138254,309522645665370691153435663,309522645737428272843037712,309522350535418326652197905,301054999191141112865397778,461828407164722774384024595,221258367852090647583955988,454574852247034997724978197,308303093242002159461669910,10142413177599551355144972179086360,149452280639919110223443344598738360367012217297945,7302192384999163925776390898785307,8276074915343750101992632363326492,529850251545876364993521701079873958883494489927916575,257528946796050270118878240,680645826567266807663659115866879775743009,4340533261760525311068036821155720071864844380058597661730,559507107137681412339651797589336661414657238081601753452852223011,1257893376467573485131124579396,1257893374253964196285978582086,1257893372925798622978890538056,7552667875638467764398658204685491341754839323545906125898,309522645665370678268042317,3763488853160777663870545042510,212686865177167964631703080961106025630,1897361961975533217118069836353783806051882473597594401577232719949036538366795072,1290502949657760048366794964834555627183484,159526751825183389292698992103164091773,28272977318312469367902432624023037561144404257758449528696119303211326929,231611567623966457167733134319433945106451524373095890181969313755970997067255,20203181668442469161864152802500089,138854030146204595962243907844602603857515535769084,18174940694777642454263415810039295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5025681593714266612877350963325902054073276105009551162653337642284648943526520626032950881492482246020438598062436413368610521292652312296178627591848558898301652109326412117249720824752589713143337915530744725664211500216772359641145357927456942251609173082378906804498012976328738148927204934753787869786337343479651011053930151496160839801835411949611170968711985081433657226834587872502134726762517467333769605758227796780243031388713045798808166671444496685639371466110061235674107476262280120950678924530098371797422177683874658207365253431918490554518484977718249109398973033257978027513857575236507272645985728495921137310200576877001158083906639688288943637976020039799384149783189453255661669056259866189589665537618092220268904675627896432800543036801968014145141603271789202232538951336300372692006840783203281256765611368015809446842743594246770962691281100397537950731388087936005755371372959501262614133067375068925713994244244808898762797081230357518216567303968412082124704692115009842229369760692184071728523203573862803385059855527456598562672348096614153236437339677683334494413352177125890973389056456591870528906041235626612874147227560712654951422355732120516745080220652750842184278704163338650138568577645210799705406761156701171389734478734918402754080875614871995536473054936068237686421949091463192642170921789818325403213941001533111030159375289188972525358831256643092391935583819891582720950388236221303561443604909810486159436084223869487450445446780013786735080927367617325476994986684765913159473739142754005997496585159007902011055482869143787649743765113206083871293192632585327695853764206588466327047973272879550462005575150465056184691466260824426996431466992524314908281556914589639849853406473280795220989920175879570202098387992949551934257598614787983608269690448232949560380315672258259419708499406749081888840783208517370132572783986576918925865738809314526193755234646100819168359551234410106899408384829750468565480312545515845883252692936190577758127865715019847340329172736745435327447308091644723393335811446416335135959549997753656304470138536712037983034201558210693487662607924449290409522302542778274337955930880965084555735645143060587056701845851103983396115664927039080999981605992761562128287634385995683709496539125581798229207007653404404968768698535987353153482533248210533908552179832978648614689546110450604580218866204627260478242419344173906473988362624868037242030417704737424946991391330437419391746957892610199299071607879746014946110420711142967774796583546245282440081565487963997327798694426473795867187862302814597393694028377085621662395115255547756756060629427586301428555481564925740937681407437504181344632701445230913170458260660958101582961585746775822510877966879322125807568623003294635651062432341408028895618236890915488565372993847174739804574889659083616481334371377039435619429889159046248802633042213245052269916357783767279668678326256112678489440953030452744698122318528492163919477990901594865534530594220759359196988482023050)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [299849024472097779044851276,1393966071680719051416052151053899150007887,290170533644843099149213268,110348280337824833009084591246181799307020939501143,3179097725453571856390997417560,304684728327155587585941081,276871759891869938404859511,2505855422015269322861316972303,6277772272346274275091271468096833877880047729270628556667,232139142824168157881966461,295005647204103772118818686,295005056854223827994550144,2456305175609279303395256868737,232139142337788195829587842,309521760131525973862293381,1328614574428545058940704318910589589397384,8564466287102881729535682803369372393160449929,299849024472060377393962940,11106990798521928566594964584190940824735195073,28272896438472467915983048988620816555431801065635594036960156513899651026,421294165647857081233798724536931496233478879152348715697000685528,257528946796050267701944282,301050276284162519481884635,299849024472148353088266206,257528356446190116398079967,6277820174524117849617936827337196046053046650945511104481,3451282949029028502356316645078775744763556636583303564159901649608677,299841940561927152966868967,15543218857898472899684853533598548406225477342771976871811990089004763708904137170943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 34887137772500114563493586495903872356345480391264912033157150047480660915505061750028824043421684558561130940290509676077677270193565133994469294399206047938215219516732699537086438677701082396233498767277330794191878470510090864147958558992687065126836015216622289666581589747234837591997454702817343424575350818587549824041815581786876800612320358410485899734612679866518813625143059088815736130052019057626446147972739862712531185651203686230104020813164439319824514212634059356821276938755262724375351169756875861324145684759883101829451895899781067028408347977617189737884253737085351333877364914835493701758006598043583105222684696170133314446061301132753923226200818618123267586338798406152318725183168410341507919892996938727490623605079165885055744532515272317989211909747191917338549377725797741837471786127230373208117339555155886020957456217302513809089430382806323662603670164418373914007302266936581443449253448808512674294572151927559870378154306975607700481901124084209781946991149971153220882704486633655180317257017116956185075453958968585079934358773356392431850098666165947811731926761934591262758948404553175512396504580804475519041048741971764236675569285071268463282276901971373142657590625079423093792745479595319643178908400804357758491787508653706332820501464038045760350471880070054988807358453106671149323591749753387075421402898132497765430401297840830826858473872974330284659515355443218615006871564061152805802372728038703969544318103828279810803385454331566830942561836140835446597135307497430098615603669503743024819081174040246528376137037802978355384089657257388842780600217996625333875050444238665047743727460649531039833210215293738922475543913284566930623099694418260902048319864153108526469344545757998311514358184313137827455867463503823429616834499462800020829744932417890074935366769114947686830834829015157888274237177891990147744825566136348419793360699274618048594619013973581570487958769849477474549277647683435313950180520715663559942925956970848368947147080878641679833052598359731330764379578475151671055870452115400333081585243316511393716891818815117366271407581687667213978229738135517565259605461689861114008111779254393877774262019089459798214067305467225043929722527542115287137108004853636304801542441901763396147225092950265053520250610865393764864650634827854633862832990730594393982637241795086598786608499070839400309438765159947985702733593366351858071377736898055950184381920471997047785078349489741775782487123893422532813873729784568415076080247575142476598407785969576766191663576701034891902408542975048570830752208580940034780963014864216438680533099016648824931542498104889206941981214888084190431909093827467520543997461874417156513954475406569983490109182004926777884788021668110296976125704341038949927031587731888032055669342791763610019586192650746657587716811495810689569808416739882340256560214782748949279543642159303730144011395839556429961583799976868708404970797894176098346286657012454653898599691316970916798)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1393966072005891232578337400257616064946191,328834907061401578908131357,117650390140403938617737405124523335710,6277772272346274275091271468057207707068760740123550949426,304684726615631593969066039,1393962083347674777474067261617422038605882,696981373615817341632513648589788972851260,3179143669062061910571241381951,4340533261760525311068036821126005883701652387030018236510,10304662507381364878620179015966822,92816461081100220736602829895634927973297193427111,6277772272346274275091271792655005245817105051007709356200,3451292822056372429592569574893871089110074485868034409111101545652466,3451292822056372429592569574893869095024592855624688172179024185139694,1897368297558255053487423107863122204776362319090267832340264242213137925381825023]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 91692292989951942380356716450783650117583780547382443794448400808189133531476127498686485533691888130298898418458805805081961132547646053795864925045578472966359440309893593221769498262309353383073617588578312864825063862591468673306370969290702136236289841596565381245001020872174816000665496052372170438891605678693874790572686384737812309100961841455701847629897726685039426638756484930914787246166623463671428361782222048951472850213253121387818458249577958919368933824654127333376304287374507725913701609019878812948501966219826430951151892709505518279416638204718408146942466212079977269590329049970050459922466007805827566537995591309578777759531450215131487221550633563875724856472785945982815392833637930981688813511059103292069615058999031285269540707092848544998154292855991343863320412174493469379673183361148874762445951780613550751344674439183685878030205135282069932390239036976666336037213631738831321473858728543138885311383886524538741692371894957208949952680403013351865846142016760233264540270149986539794924514782029497665831474992640303222548795990918835757237950832361041628283240031710107027289995170967224753679022095847766484075411652127561112001280211766742919974549897768863773819047649768626266132702737160369778045059427434134491858882875247795739918426015833174677782608872044109646716430650073628143078537565233336136571033512675385270150915511042469386488111127031838475683497562188633562865178068812921871166861253867031337604278399163054573371798097650106594726498878639557117270437901822957628976846251357010100099815535218711179883310097018579909083326205381695051466642091535429182803603539628496839911327637490687733294688393938056988236778831420317049934355422944059535639661783239628644138365633197515942705746564568607512929548890640310004266642412420912990119871387826145516746428718442426575830414889991118666099361213426992280751163896751413430132372833967759016529087575286101342184230733317411257658940290359314633864322177093360739084993282686413236083082666483046141640446655074533348076652594850290732047024419831494626577763252273739338318832715613620878782385675883850681118444870654519417212468234186832909864681812996309399261101209623949644513514925495273319359715224789995666823301933464411022838607470594228966067159187350142282705146600127957509843746412353597535340627623097955104198718149400112513520280357915149580605837801502717611178734994339302123240977337600834611373030495221889670178384085565930466039119021484255630065224441291614688080472888133683163916107271742232845430424605097392030171033530919886554932250371135645172880475781887845699189891538535510237886167737931977858456247574077861110059961975162632111123061590500220163912889253717179831574228780985505812474391456329563939543672175600920125498009974185234285815520886460799760621189449650263970493320050612114956858155342436293145872838290255926298645920433289937602323977496292083198365712738154912296191839381295886187319229180998521892559024323758616266398629216655322138257942669566159618909)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [421300393317428275096749215685286754763744245071300990489446326793,529850251545876364993521701079874401767510434455429793,766329623089144808971102474131705365877661863333077868,6277859085543710147577231082242187121551179954906997171053,6277859087372014463712966644262039227353883706385614775153,85080895838114635156693484116245717879,14361619890186027447081242252780408,1230505017169344364978843008665690000649763053821794134594624292122822696604281673382843622332,27449926251737575039990,3451292822056372429592569574893867100208667129093138497702656206939130,10304662544862787743228544013280252,766329623089144808971102474128077112679292079044830205,5709682289066254707347074024588518657725244415]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 59194600054252965138160590125747582541963490794199787591392428359496753405477441166989029335372642523108727818551244475321019599175921964651066771172370187248145444897752780623928492997308113349671600334505724571413138602354424511611038286095076841816759823431173532732732676594262450845263977217608967800538376221035629901262478763186180276136283283863755606268233697306281277220826286813281230657174611096397230563855382755432173180578307245476274693151618397930540287042529323189272553747945391792634450868837263900027630742060476319489477825118759048227707614458640426126336344093057138275636426770253988125348240182220319332849632306140443640410556215545470744647915355427316294022238159827207389132707657251692163824152026692323136674253327596441654197643908916781782886046366094476773648779288840187120643992983305073229808703318114557599346608641993979030332687047139583704969579229943828076651904418473554315393782276437106018348622917979123437218552997992052948833050083584727969717220475154633607841258247346154516178183000464656974420499871439274133852022872914146288279759235795384875656170724171066746179172758684547373290383817213367141642318141030280401170041288998715420867655631545099464606093306016194990659520848061603846087226021668342334455633834633400308276662076643630575734253275485064902524639762066641119700710443194471831398637690633772498058122793555090864832020413494067395712084496085308566245849268681371813016922368961221300861026685773697727167562556260100832112728334176752756988495185302886630136538958846905414650296704408688515913150258902498823557755262640989808641387878993555169829148800343151369022377104427496742467905991606940158204399871312024790722483754524762182472680311182506873169313629282267401148065750771697516209315809433783929727984395364115628865249385682411840777663112866945852835429294874119264752566733062259779590186926643885273416976038398101507835041881534060434099926306887450357086843219230768092634051897382081249639336422763422282272474595844643720788280047781499494170945674299948578731243129150626863007160726582306615998200305694506661046025701191194222815856702124706489594409510172168877780634538706879786818937308392680752649953324506327300458408817208278623024197807045765066927738324612947386046660133217025227754607235562529954765036502525017708678524030187145303823740797546085060692580068356303194376996234492886823250609856896304087415398711024424107990814666201197592210535940317250929670711582631070824006728551638499617984946524329092899600757322561867395780448658242591053046002464922324108482296312580334418733285090714953093496226223921523554711506887797252319248199094744903748507694417874963793181414053636862052198581598066920241787626839350532095282502626424045855234581657983884636404218462973749068739947952827555270348568699866461)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766329623089144808971102474128077112679292079044830615,6277859089929642329042046751118487684607378990783496725923,766329623089144808971102474128076817315214117578220965,766335835898372937415419105039518243250086938921936294,766329623089144808971102474135332143336505750857196967,6277859085544289988731793832828054829164169294078471841192,6277859091756519375705675398873093725502732765353412404649,6277859089564266919709321021567566476428308235869513590186,766329623089144808971102474128076817315214117578220972,6277772272346274275091271792655001617268686718450030355887,421297380308595289489982574509022476723633674275271788556251833776,3169277630613869799247730156979,645089213980367829203609467258347722578907322850680609084454217140,646734718537689035245764436440905073083890059306682065696639428021,1897340247425053167589713092786397194363268014581003902442548408574025253520680376,231608916922003560496791149021777001248705170250035474888702197430757605811642,19489294665386769795828441965916210429450694591037535670381827882702850276043092731324,1897340247425053167589713092786397194229392762666904196430437874294613351186310590,1897340247425053167589713092786397194363268014581003872728360245382049817395439040,231608916922003560496791149021777001248705170250035474889145081426911729526210,290169647480448267692189123,301050276248127121098679749,231608916922003560496791149021777001177922448542711073776269618032123918296519,18661936430518080918352940737373640,18661936430518080918322154411795913,18661936430518080918388125109462474,309522645737445873887749579,309522645737445874961622476,3451281303524471181150274490109589199161137009859792883111142851093984,28272572866455512755955950808322415091602658760951764717439664962407769593,421299188653489156778706271972441875161450493464027842063065687551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 33052185562357610251173229349884999359151436119650627053753377417830758757507036985237325380964978889917792977872581232811071219471842497574669409233719075494929678671258060150652740903687898584111484272852763780367656497954552580453154202127376363508300018467069485289082280945947330441733198676662566309736454228145368927663154019142863874158603569936642008923789369015403414488559681761656694438913635751102749711123266133124729949956628606494980799932869909217563481366548983943121305087720499501874768887181638580110891529386368980748174080252400308917444409486779718024631584248603922698056800092662963282372255422459398376648321000818483514224814593495955499534196575673398832663807916033749307677775246022110044856290107513883629293469100804785570884322801500355588912972222464080898095102987918211685062219539453846535143728050322102535156239917885302118827310393068070434776631309727076693136444001344431252808495134235976346236848641864890129884712115993114069804800112763878754511881900744511274230876318117389258523930831401327220309615818367840225349531472911957163167930723975453982573038731218123958820277566809257823163405154145104404603093309594028897651901905050606812322862329776386195389240659851742582572524867812095097258249072391227429727378593948187571459377035710488794910515986380448194820175549271794042948739892993071229605131982719947996944327798524815091392342340927084978649713169304762133497282880988537501584130434606560501466840888600591553792193702075686113683862590756978645201339253555956462284955130880953939515646408756263065831373360251306147131012154841843679479644578149205303214557545095598602454033686440698420303128725455389395652059269484051358775156734214727826202415992074051295727364359269431844385676153057757282810447367884783972359789763411928657562595147241055356418479683109088772552590605078732450656544417958784842259621479902073951019638786721884611232517859206531750584185480608708351163807743352791224172192437786415809948708784980146345092202484263626795745579131476502304041426302613022416087763357340751595617615995956680397591952895967994141892146599595395044639060976403545754415053822829211562497883594712514765124724140648442147947956677188735271671596859710242468652657379441719910366900877500692609432267327908018471342324747213824802176530057793698606239674430324169359329679819515498439890146215329842659560442960174841850677855748351856905493205418708297829202458852217703380127612124927501946056023976290444492340736027001139388370539858248830243860570904486662612583024021641699835506844184811752095243058021444389498570857498573592243246594472116376684693569132828094974506281963686960655097583097875946242837286535103882477279631394843665744965302744276899711000149112883211782297191680991447393568475090890438852280221722635919167608794133906954302598805023232140662539980950976086459011922248605922461273689094440684774745675744825691568228897549610174256504463297430203412714475399741495252615462126736)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93546096568499122188855282486337502041087577171897]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 442 s11 9728 (Replay.Compact.unpack 442 9728 87714934497228299675562906142417770376233642209223206787428659979571041858134404680408312855468876475733810503828374426260999358056350270618396345400831906608042048799802273618055713864582419949548220840094692833179656758964516026495690801753367536561703754016363495270938269336048664958824116520753040414249108268716149399662435888461687757665887874658900071839655578727911890220341322509060944656787206651013770869867916646572527311981335931654807927036143365210440148989446701516251178255865320673174307838706224258401580922319725138382646138923155260598708193124154262473356677835492018573322806342337217886821002758886285195188236563494562562936802223348667911129320892652972356041643201549917521708373357653093800639128899656353920416153958243077443096334208560567406452967003043420490615407659285244689739365055800457875281765951731030292479549261241641362175489488517427250371098616783105375039952046437867978033768893819427945520507325310757884143564280515787412739960514181379342107172056131656958233788657398627490204015745104921450815815260978830887591509070609199759814783391056182365888876506290794254509419110403043064346318497402507809211604680670336635870228608854579122605486418462457097583727925717069867983456836880904176031003874153763201151509151253856994613537399032750767107268699156435388495174722413839679749656489530650834229041173025540214521707278641547594092705623788559763166525442805748573054221864326081690034629009673736928499007926740518312736863213701454897385890376326445362022785979517424090805777682493919362151417109633924169018459348450480941301064667346782188013518965487059805356764290018112893348171073042632219443708096572721898664381196230945138658400961869107949167937335035794672785681670190600275326961614935389000853561926443632936535440512193033939100113643224075166078163795326455748607170275868774047742195739756778205684867872588726470614644391228141419311138644926636193341708091922579274742277456913890415702639093845193937192583067026100915964043270730306533966073288807739150606740843687399142648489693786349312821639572662699522436759735858700157744219202180920023233063860217610355898372957238657068088421757261431811509070536298099440788010345952454229187587334046185220687482885988074722631401041731290731171771062351328984053634447006272601342747732362592248491117407658914143903709223975852542769041524781571455289106963439926239956554622682427496358316601401637557454168575328028980151092781421478906889262006215558278800615858786526760578112399495035393334452694785875272895637985485804677915886032)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089264276142097501577386559749503862899558128023568629480698429749329920 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10169
  rw [show get s12 10169 = 115792089264276142097501577386559749503862899558128023568629480698429749329920 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have bit10 : assign z 88 = true := by
    have eq : assign z 88 = true ↔ Seen z 23 1 := cell (x:=23) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089264276142097501577386559749503862899558128023568629480698429749329920 : Nat).testBit i → i=40 ∨ i=44 ∨ i=112 ∨ i=157 ∨ i=169 ∨ i=177 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=224 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089264276142097501577386559749503862899558128023568629480698429749329920 : Nat) < 2^k := lt_of_lt_of_le (show (115792089264276142097501577386559749503862899558128023568629480698429749329920 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089264276142097501577386559749503862899558128023568629480698429749329920 : Nat).testBit i.val → i.val=40 ∨ i.val=44 ∨ i.val=112 ∨ i.val=157 ∨ i.val=169 ∨ i.val=177 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=224 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
