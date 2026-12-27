import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275109379))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 20342374440963))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271621)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92918464454789) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 18143082831885) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (leaf 85222151577731))) (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46731190509587)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 6641530511650192507012)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957885309060))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327059)) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 118207768879251) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 18143619768329) (leaf 84626873552489231146975240))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763)))) (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 85232590957989897410068490) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 17044242358287))) (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572064459407374) (leaf 88521357615255)) (.fork (leaf 122606352326811) (leaf 105014166282383))) (.fork (.fork (leaf 122606352326799) (leaf 122606218076303)) (.fork (leaf 122606218043535) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629)))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (.fork (leaf 87046201075363972919820304) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677861009))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 21442960056323)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23642117529603) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019452690563))) (.fork (.fork (leaf 98417767637123) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528357404707)))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 55528894308389) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 125905424130211) (.fork (leaf 125905424130181) (leaf 8412526040113556504708)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 127005338443943) (leaf 8486322024707295297670)))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 57727112241161) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 101716168335525) (leaf 101716168335497)) (.fork (leaf 128105521160359) (.fork (leaf 128105521160357) (leaf 128104447385737)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128105521160329) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 25841543503907)))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58826892337187) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 26941055131685) (leaf 33538393350187))) (.fork (.fork (leaf 26941055131661) (leaf 59926403964941)) (.fork (leaf 33538393350181) (.fork (leaf 26941055082509) (leaf 33538393350157))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 1433647)) (.fork (leaf 26941189349415) (.fork (leaf 61026184060967) (leaf 61026049810471)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943849737030778894))) (.fork (.fork (leaf 97318524510351) (leaf 131403519221931)) (.fork (leaf 105015105872015) (leaf 131404458745999)))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 91882494649641645491159056)) (.fork (leaf 106114751783081) (leaf 132503030849705))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (leaf 106114751733905)))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 31339638464533)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (leaf 66524279136281))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524279021593) (leaf 106115288604825)))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))) (.fork (.fork (.fork (leaf 35738222026805) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 33539064504349))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 35738221977645) (.fork (leaf 33538661785629) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519)))) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 106115691405487))) (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (.fork (leaf 9371806279240076607646) (leaf 1581121)) (.fork (leaf 96716463925156082222497824) (leaf 7121298999747529801888)))) (.fork (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))) (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 55531042086981)))))) (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125908377215173)) (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 6912925767) (.fork (leaf 5839052807) (leaf 6912794631)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729796874311) (leaf 44535120453641)))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 6107537483) (leaf 7181279307)) (.fork (leaf 7181393995) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427)))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963)))))) (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 53331750395921))))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8265082710607389065360)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 102157552558725185994768402) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133605361377491)))) (.fork (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51132995624981) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031)))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991))) (.fork (.fork (leaf 119311441649815) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136903761928345)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))))) (.fork (.fork (.fork (leaf 9150593986187708924056) (leaf 1794139)) (.fork (leaf 52233044189259) (leaf 51133398212635))) (.fork (.fork (leaf 52232909905995) (leaf 52232909840411)) (.fork (leaf 50033349713947) (.fork (leaf 122610379350219) (leaf 121510733439179)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555817045) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 53332555767885)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 51132995575837) (leaf 105181121531399715726983244))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715324264476)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 1826911))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701855)) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374)))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (.fork (leaf 140202699612319) (leaf 140202699579551)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 70925010313305) (leaf 70925010313249)))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212113)) (.fork (leaf 123710025212065) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)))))) (.fork (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))) (.fork (.fork (leaf 63228697403427) (leaf 106993846205060452603936802)) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (.fork (leaf 133606032564387) (leaf 1876069)) (.fork (leaf 59930430971973) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474179749) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808365639) (leaf 56631493189671))) (.fork (.fork (leaf 61029808136231) (leaf 128108608413863)) (.fork (leaf 131407143297191) (.fork (leaf 1908841) (leaf 66527500755045)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 108807456308923179341512744) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 128108474212521)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076801099)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 59930565189677) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 1957999)) (.fork (leaf 69826438324271) (leaf 110621361578709332567834702))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 9445818464107210014928)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851)))) (.fork (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435)))))) (.fork (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309182643)) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283)))))) (.fork (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260727))) (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 70926620893241))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448))) (.fork (.fork (leaf 9445854496202495295672) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))))) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 139104664527069)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 116061638510497148122693696) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3457285)) (.fork (leaf 3482023) (.fork (leaf 3490053) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3227913) (leaf 3326217))) (.fork (.fork (leaf 3178765) (leaf 3211535)) (.fork (leaf 3260687) (.fork (leaf 3326223) (leaf 3375377)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3358995) (leaf 3178773))) (.fork (.fork (leaf 3277077) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3375385)))) (.fork (.fork (.fork (leaf 3408153) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3195163))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3326235) (.fork (leaf 3375389) (leaf 3391773)))))) (.fork (.fork (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3490079) (leaf 3522847)))) (.fork (.fork (.fork (leaf 3326241) (leaf 3359011)) (.fork (leaf 3211559) (leaf 3227943))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3457321) (.fork (leaf 3375405) (leaf 3440941)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457325) (leaf 3506477)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3309873) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3506487) (.fork (leaf 3522871) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3408193) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3195219)) (.fork (leaf 3277139) (leaf 3391829)))) (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3490135))) (.fork (.fork (leaf 3195229) (leaf 3277149)) (.fork (leaf 3162463) (.fork (leaf 3211615) (leaf 3244383)))))) (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3195235) (leaf 3342691)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3309929) (.fork (leaf 3211631) (leaf 3244399)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3342703))) (.fork (.fork (leaf 3482023) (leaf 3391859)) (.fork (leaf 3424627) (leaf 3539315)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3416479) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3539327) (leaf 3178881))))) (.fork (.fork (.fork (leaf 3309953) (leaf 3342721)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1105931)) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (leaf 10470088732))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1105999) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))))) (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947)))) (.fork (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (leaf 10603446283))) (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 647179) (leaf 1138767))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 85771570872336) (leaf 86871082516496)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 100065222246416)) (.fork (leaf 102264245534736) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 102264782405656)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 139648178307096))) (.fork (.fork (leaf 86871887822876) (leaf 95667980976156)) (.fork (leaf 100066027552796) (leaf 102265050841116)))) (.fork (.fork (.fork (leaf 10469629980) (leaf 13892812828)) (.fork (leaf 116558702215196) (leaf 123155772080156))) (.fork (.fork (leaf 125354795368476) (leaf 131951865233436)) (.fork (leaf 139648446742556) (.fork (leaf 95668115193886) (leaf 100066161770526)))))) (.fork (.fork (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 139649654702126)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266795671606) (leaf 12214460470)) (.fork (leaf 13893025846) (leaf 116560447045686))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (leaf 139650191573046)))) (.fork (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))) (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 139650460008506) (.fork (leaf 14227767375) (leaf 14228774996)))))) (.fork (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 139653010145376)) (.fork (leaf 131956697071716) (.fork (leaf 139653278580836) (leaf 139654083887216)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [6, 5, 15] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [12, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 6, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),⟨(m.upC 21 0 [23, 17, 5] (by decide)),(m.upC 21 0 [23, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 21] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 1] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 63] (by decide)),(m.upC 47 0 [45, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 53, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.upC 61 1 [57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 1 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 1 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 3 5 (by decide))⟩⟩,⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 3 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 1 (by decide))⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 15 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 4 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 23 4 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 4 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 40 1 (by decide))⟩,⟨(m.bitC 40 3 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 4 (by decide))⟩⟩,⟨⟨(m.bitC 45 1 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.bitC 46 0 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 48 1 (by decide)),(m.bitC 48 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 1 (by decide))⟩,⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.bitC 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 63 4 (by decide)),(m.bitC 63 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 28 0 (by decide)),(m.pairC 26 0 38 0 (by decide))⟩,⟨(m.pairC 26 0 38 1 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100441601,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,151735020720144,81369497767953,310099059052562,362875617185811,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,59379265671196,59379802542109,332092513292318,340888606314527,85771840229408,94568470122529,367281180872738,376077810765859,393671070552100,19596021797,27651706918,23354118183,27649085480,55572729898,57720213547,62015180844,53959954477,57720410158,62015377455,62015639600,57718050865,62013018162,195732667797556,230917039886389,160547220000822,230919187501111,178140479787064,230921334984761,230917037920314,459649822396475,477242008440892,477244156055614,512428528144447,459649820430400,512430675628097,477242006474818,24430153795,28725121092,28725579845,398961164933269543421546567,58794086472,63089053769,55033827402,63089512523,63086891084,34536232497912903700558,204530908565583,169343313154128,239718501879889,459650896138322,486040249208915,521224621297748,459650894303317,486039175204950,521223547293783,521227842523224,521223545458777,21745864795,25503961181,29798928479,21206896737,56109797475,59867893861,64162861159,408630210234900743977504872,208931102888041,195736424386666,208930563919979,490440443531372,477245765029997,543218612277358,490439904563311,208932176760944,204533591281777,208931639627890,208931637792883,200133397287028,490441517404277,486042933760118,486042931925111,490440978436216,427975384820241810414702713,244119770468474,230925091967099,244119233466492,226525971714173,244119231500414,512434432610431,244120844341377,239722258862210,244120307208323,244120305373316,525630184984709,521231599505542,525629646016647,31947657352,33021399177,31410196618,31409672331,31408623756,33021464717,31947067534,31946543247,31945494672,33020809361,33020285074,33019236499,26577834132,22281818262,3664450022650534889795930886295,66311590040,67385331865,65774129306,65773605019,65772556444,67385397405,66311000222,66310475935,66309427360,67384742049,67384217762,67383169187,60941766820,56645750949,266113224183974,266113223659687,266113222611112,274909317206185,257312835670186,257312834621611,257308539654316,556419732115629,547622564827310,547622564303023,556418657849520,556418657325233,538822176313522,279308438048947,266113761120436,266113760596149,266113759547574,279307899080887,261711418069176,261707123101881,560817778692282,547623101763771,547623101239484,560817241297085,560817240772798,274910926442687,279308974526656,279308974002369,279308972953794,270508584964291,270504289996996,560818852565189,556420268658886,556420268134599,556420267086024,560818315169993,560818314645706,560818313597131,552017925607628,552013630640333,379611858025047785011482831,3723878398533908715133967536337,33946116849130403926228,35421892403824187412695,374793864665728548109258971,27451673835331179581662,309522645737434884140306655,3367337155829698736959615799520,1851340786573205404646491160354512563736801,311907879299243541086212323,23909610725211147210980,2416152806,4026765544,6174249193,10469216490,36780085484,38390698222,40538181872,44833149170,3490025716,4026896630,7248122104,11543089402,37853958396,38390829310,41612054784,45907022082,120960507810051,129756600832260,116561923903749,116561923379462,129757137703175,120959970414856,129756063437065,129756062912778,411265404080395,411265403556108,391704363136410020340699405,391706724319651455163306254,33650680691584670011663,31289353326164871090448,33650536567599693697297,394124871286943072905269522,33945864629959086248211,191337842970900,200133935993109,186939257491734,472847183614231,481643276636440,481643813507353,481642737668378,226526510551323,222127925072156,508035851194653,516831944216862,503637265715487,2525699939344351588937154498848,101210296610,110874169635,37635807919851809476901,379619974628471217820340519,111947714858,86177911084,110337102125,111947911470,102821105967,110876397872,3733767402735228284338795843889,3060334074553449714211733901618,658865096222756303902982649870322852565299,114094936372,25475964284228668315065503156441399,473913975381508598435877176,494455678061052546466844986,2535607095586705494856107430203,23041778044314926414897535674814781,2535534551182010454857556201790,2367220645020199975997378335039,2535607095586705494856107430208,295012731600610359648588098,2139382855178826834701491671363,113021456708,82956423493,2981099858849717077200128315718,1911609144309427916660282003784,24989077512599129068293972283920724,2060165574030118826483497963862,696978715322273208257674721511243397075289,85080409585215455019622469322819801437,2535607092487093927558254367073,85080409585223917500413821525277938018,278084965896596592349352292,302267613945190947773813093,291386101679666085457367399,110339330408,102823137641,84567363947,116242747756,2416750342639168027681126224237,113023684974,110874038639,101210362224,222465965398038981542449521,1709784646780773366659653855012440492937587,113021522292,478750269027835068952154485,484784271504135513069195639,3723878398533872666537954611576,3819501137640591738,3070237586602510439716137668987,112486027644,37783490022612003590528,2535609512110016986025940717956,113022505349,2535609513438380717716632736134,37783417958417406103945,3783299521305122794240196153738,2535592580064073812629827588495,470287788290532664729211281,2535534551182010452662828405138,105505984915,8600633083084023788327799076557205,470277161668759962972721558,67797605706495997883648211980384342426,84567036316,3070244840157428127491185906077,1992894264339822927009259099388007521128865,233349544833914953000489378,2535534551181848309879687385511,81753850605307540441347916236635574697,85080896402656397139494066357909393837,105505788334,3723877189608053071708579172784,70456386216624327301416111297609929137,111948763570,309522645611327497235796404,2535592586410618537690993824181,3050424501049752422387882791352,37783526058004213338554,25151356591633120091278263918105020,3783299521305122734857978089918,2535592586410618522293267632575,3723877189608053071707773866434,2535602259293131203978389131715,2535534548968130914852006564292,284130628156466261864092101,25475964356764217491936660864537031,25151445801896717317554086385226184,2535607094258323722372988277193,4169529558678970041954773569995,83493556684,9817300338970708342938067867996623,114095002064,2674044785940832235261180187090,102820975060,3080149578991026791500423827925,295012731672674566863458774,1881880445346907620353327534551,101211345369,309522645665377284733538778,2466266734841771506305476989404,2535609513438380752900200042974,2535609513438380695726400180704,10304078169458791172989369094705633,309522645611292299977789923,1822452069906183584195434549732,114094805477,3367343204000643734258936058342,302266581756288516842918375,3050406367162458202950262493673,309522645611314291016176106,3733781915305984538622387294699,2535609513438380717717438042604,309522645593277903078920686,555392668548685884668290331002590109766128,3525793483219698919142050632177,24339961175909654795021939850646003,23204007592449161808782309384983029,25475914766626949163754738743677433,25151356598886822673028004585443834,3070237586602492414317411734012,24501695551654658545891650421953021,3723878398533908730519077163519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 53416412577702839849314480978996460933481181919402888840909614825674550360548796463039755439764902394118945672747598604106126952810295918184248821817168044554185169894946331459979425477102831119712148841230869900991019735721605125132591158269365373899662888776045864745926685813900586815897759052807597350273985830522271812593119412715568540970319639992674552123254858446108308302273276053245760598946046357794228201901263307524321820059227198374139055117824206831393586733338017964553212307979199692619429608664203571137121418482655136212537744749568992531659319567087155893721059556840677400836885318051832773138247999216896592636607615206796208565632822948865294265888357620340828132695803345676984827149371134558817692143798647645246329917316206843640184675469804456247734954122519343208934821697336698227121885928714264178557090716911921391557461571014038600711008383952755464005541161164132575404554614515719777264795237343101973132835216847660918641479978658120732623337376419030267763281523072641475923043553877696690216005995491728931026953721500016561536804051497603174192125907095783765098555053741345635651535236283229586806771322104397459641470820106815128609700532597307450923057870659876197393398379696302102166177291613639361250069780377365718023578560792331808385118975327075595014852181041331339409300485411185856223466382648618746203065896870478120638077593181765199251153136958048949058402687388355565749801721165140396472948380568809652005292776514502702119284040285127837031273226519575655023557359116980141058827028767818399159792804094851377731249196836596743314116575722091888371940161228896279048551420519016176575460808166166072831417822912108471774917081530678328512960087998759952315078279326586521701445434618570956677195870552210361727652295468375222653925056211447340459126687689770265592089635591940374887868815300408199458850062646478510500128793668958769331317829149544549592739241152556545308955672513381737583981123884424823915557896183819107818994206220304539667699533409496864437684068618494227342432277499824997825275835809715364861784484121677599934148636072073916639411591565999702772272606389818849304722267980230920723089424551126015836587571925389640258852597371921762126093921252431969167243217133851404615909479839640340656940153897841184036571949013424841444223001775657242183335645627615257833351953701085411827916793396413691801375228174642731377897817178354774128109460664895639461940181767624407722342988081130426864138720232274506541634819251847873975734137129953799118072055757788366098393824547313702528161463919580803777323947682620560073349232126998377405235468669504843320694355967789274135489550907722682663829574151956726180433396398389323778786519833798941378376077647864291536173523626589314479493742682886007166070049271360041539691511688594917740941657766698170583556366538483722624209179613137113628846199154958099203393069018523979354353794866064870974188051443755946787163443988741035479732699111132157160264786343203688589547670026106433449758672652992348705809392753113510438480236898168660532341397397015222648036663345048059215512864575481127090584662232397687908372817929435194071413164888344749736712767548407278936650636300405002951112630859315643105544275029670657691936116756990583532071319276123324724158791370118067169132979987216815814064241561607299003105224311866585057769257458583225372349420023458898531768375630019066203210270508647334635722782768914958859221357216910506162046380357389969028568767919458425102704864826669522673139934430972699464616216124020623448493844099120541695882160219548256231798485108511232262293980712719647239275626674891025831642413689082407156571080457854831344760676517294442668649146028537494470949232874913749821089891427257344638494307982291699868173567516952790894379088758021510801577924502799481905039783587703378277773957333715829761983459509185343170263384629902547494036173971462029283642200495827856770335279343912252112637176164435635528952581752350867883498922865091810706088610221765526728591337006689456585127737254112576453502218158580212902866026551540496029006673350370794904123708813619112423850372294206040904045961715727998658814057909753458819203998944205008994383099403357313194243819246163338419741742118739554841873836447341346755901639903984669644929920172364590487935507841577501978388793729041859804829700195654565890)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24989077542822864908519858592584192,70456386216624323759461067773664432644,23041728506159402222755218484400645,111946928646,372358007887384040822149640,115170382345,461828554846790351815905803,3050356800613450082208637424142,59818018515166774244110451217749119506,30992789678531565930422283925426707,3783298311641415349487571767828,2971226568764546165034475196949,101210493462,479948568225676996370371098,479958604479581744309408285,70457359891139638563532955323616924192,3060266366442401038075685769761,115168023074,3060294170850303987673679401508,23041411575373539355751948296426021,3050424501049680358194627777065,24339961175909507221069350174233130,116242682411,3080135061992547499192057729580,5397411943328352264340736648421506170493899310,30506011840789780536677421982454398,25475914766627096899847914417197695,1938453072505124126963317885607733932200577,84567102084,25151445798269497118827035401425542,3733780710070000138491606798984,115168154249,3119720129029576518541408604811,3723877189608053071699988222604,101209379469,2773151319101256880726643184270,2535573237251032055952574288527,3723878398533908723922275439249,3723878398533908688737902826131,116242879124,25475914766626949163759140548285077,309522350517419321306485401,3080101211478870072072065389213,3060299007143878265344639767200,84566512290,3783299521305122741453168022181,115169989286,4248750463800889492696113746599,3080135061402197639036995769000,84567298729,3119749143249625618192473395882,379621450313938518376616619,3733773447659456241663342318252,25475914764209097614608468057952942,23041728506161468258095874416710319,84566577842,77103986340849304360926141043612717749,3367345621852282965716307153590,124241644672736649911964044204494490398138194072247,287752387290192786956194489,3723878398829110705295390937787,3109780340941191465814249509564,22717170333585490824875045145940669,162184964378319173067663356096038965950,127895220370994013727906730510039206600894300590786,3050424501787622185336264856259,114094019268,110873252549,28558900526089675536221329599468230,109799772871,4549820300882864046527025410208304708802712264,249922448552422044946299815446302036684,24015571418791378817272311907095246,3109852876785534289526578057936,309522645737434884140307153,116241765075,23041728506159402222755220095013588,3070273863969513885511768937173,309522350535497500080345814,2387025268239722568324058223322,34831632655246777520860,3050424501049698372594478256862,2535573237251068064956504904415,111949288160,374784861591768861665694434,3624823851101936661010415194851,3733767407458171298338078069480,285340734711801393967174378,374784271350003903954096876,189424401348636873194902144500269454066,691534197289090745499707799550777822417656,84413117695186279659306161701256827641,10385851611652834860714722671235840,23204334447303388507430738125689601,489630011036498777707057923,10304464406751048211630740917883654,3466348180898822679940456747784,9612955464063916838501131592525276676139279777032563299085,3783299521305122770042350179086,32470161148251430589200,454574999821002989960434452,379620269776376397172642581,3783299521304906568672933286678,116241961751,114096771864,23909826915584906826522,4576057476125528860,127895220419994674564521869248765150071068923040541,33649779844097590301471,35420667275173707649825,26861378024972473799459,23909718829193849738021,166172485690399667443894345174160053032,34684040540910610682666,33059484033738884518700,2476113429001218344082526769965,32321614270791040504623,256314707179050564649095984,307094610216265481500693299,224887063195659512342090548,3724005336778040008708384887605,303476393019612087007187766,3109852876342722328979213030200,102822351674,3793203037191682791817545257787,37486702611429177889597,470287197922664710911759167,33060384698677232177985,1911606726310358863196350616387,374785156793719442012574533,421300193161343472463199243748149022305738256401096110430722888519,421299991975286958298484215292161490800762655425133192017159295816,421300193161391368795571475944937373455136077168371994137099408201,421299991975376763921682150661139649162546451700300033873805742922,51428270755452982664522430239217114490103637326975669116506955,51428221646741044442736131763970694920072056834538551293416268,421299991583010009127642370724614459062669479926626934888427066189,421300193161346467445608064400741238523389549276168426211815887694,421299991582968099836816667552424651850283504418735976738157138767,421299991730111620290834473803411860386841176268528713078169572176,51428221667694593104911627544735723903409067546557512606815061,421299992196059114595634366774839392677744703152906522547142955862,51428221679672696085724900052982222297459994679844887468610393,30108185147923100734298,32173968282603196322651,32174472685761461818204,27451601799733551108957,33945288098829181195102,34535439789602838221663,27451890065298370401120,34535655962384952005473,31584104809011551474530,30108185147923906335587,31584104822205691007844,309522645737445879256585061,36750112020318482076518,340930363831959589640278887,340930363327552033328272232,442483380261475680100225897,336094069753274360757031786,319167042423477278177629035,319167042423459685991584620,355439244338615427194229613,423142632912737698654917486,423138205676134613663028079,233350725623694065024930672,309522350535479910311269233,411052636774753270960886642,372364058473490014717514611,454574999821002981101966196,379621450313938522672108405,374785746963422407639733110,1198400920284492276967687263095,3070244848864345375677988148088,1257819624170995367112986006393,3723878398533908715125376586618,3723878398533872686328894493563,9979718091468205620281728056234876,8600633083084024328786146398638973,67796956609947007405797159546214552446,493256788495342665231176575,493257378863210619048629120,483583611051007752809288577,493257379079431785848836994,4278468282136083506145896502147,4090253029095270880087980479365,4090272371908672979719595070343,4209078345839049337029869605769,115167761290,115168220043,4248692427096181505826641580941,4248752881947676631531862561679,4129915477421837873158001595281,113023030162,104432898963,105504412564,105506575253,475112864947218479671546775,475123491568991181428036505,475121130313705348586345371,475123491785212348228244381,106577564574,106578547615,106579530656,107651503009,107654648738,484794307758040261008233380,484794898125908214825685926,489619974782594029768020904,109799379881,109799576490,109799248811,109798790060,109798986669,51428221658715127535794180961058469886805408848770881870533550,51428221658715127535794180961058469886804228257150164459230127,51428221658715127535794180961058469886802162221813908989449136,51428221658715127535794180961058469895268037160025875769889713,51428221658715127535794180961058469886800391172123501766480818,51428221658715127535794180961058469886803637961339805753578419,51428221658715127535794180961058489709562220643798049204114356,51428221658715127535794180961058469886802457369719088342274997,51428221658715127535794180961058469886800391172180678519722934,51428221658715127535794180961058469886800391172125702938334135,421299991828194324773225930432990985332518158843516763310931252152,421299991828224261442504841603861776676572826661403778085035611066,421299991828194327696719848715742587905671548110736659918284559291,421300193161376397171639019425119702454816552180652145100289643452,421299991828194324773225930432990985312696611105115303362448331709,421299991828194324773225930435650496118326103933299897876945998782,51428221676679906286346398210610593037381216549627461249700799,51428221658715127535794180961058469886800391172123501767037888,30255578934535570723777,34682797512225863111618,4863988760683451333,6277859074216894019626061492790570148490993932667821921224,6277859074216894019622737530355263750396834301389582013387,6277859074216894019626061492770748600752592472719339459534,309522645737428285192541136,39845561740338169025490,3451289536271008057201915626829277294934818999982946223066997847397334,423138205676125801732084695,1267804147680352996499180032985,421299990822787447265498691577977808598835609254130960210544989149,305893801810869576514278366,291385954105665107338073055,3723878398533530386369204687843,3070237586602510439716138193892,488421084496224636411909093,421299991288681059658104440884328577861008436379135901543194596327,3819512132756706284,421299991828152416578927863228034047264333980342238371415189787629,34240327906621554660335,231612119898493680807662497068841645775434290274201981006297743944796372210672,256319725251937743998358514,8544979002264803315987478665679209764181368092240906421835321328169110345271903602552624033207286,4169583960339879830381898830839,2525699944067294602927847085048,249913038346299138246847887147439756283,3070293205454462146271476519932,28272963854800208119112306991917681030759625885417926994066200678368711678,220050179325580278501151743]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6923098731459356392615017094717661035678495371303269546582465086746243541346652708516113467550566881872838123507506773657294743140019947725381499518016632770793119667117931384850588775488127885514930132826924673710644588724024840786950157111854384704335474377690238881920003097091636869768488436474068749189618824445103866442335707242075454266925885441896433083896611265112873820527280025866490974933060830347857243070727748860343736561177886191357712652175251423167295960639967593979714918669203748612915338411805332048560820352287228099469197022367926666089262298932386741487574363765165416425487136356986124982981403747273362444694021589234322540844022978270293353921752146690155582585543734113751551944160486636956907098552820117944303675239941618033446190501887255289356751586032172434424259313563791138663351658660280283700664665750847816340750067434960466487847533866861038296459366887501759873263364522805608352710234335360981065550362583466240320205752418739092281156134567378170262378381332585709201260030179570528894208238126034464644665324607375792149780522122970352310184649075005392242401421417681334308604255088991232656835325693851629170421994554743107614058796074985440956861872124192530082054925443873180454767169301284033820006358674636757273213768143374316467130324352813714432565076532563082610963454314822659822796448467098850674740612930565350259065825133354537473661980212674549823613337354217357440925603590195894473322534894328309394164059462874698705584866036681064060802566047781578627184236035266953929985916124753410117724090485498409819487781652992494315847945703110394843396750094280068131703056259949249399623151497513802288269885065588636615108838884391642058514109559637867247759796905264022525640527398586556442474938049443999262772797696667532213282214809188406188744077960031530738296423284842094882016603171064866734462573571234074366433774899126604850872570092768955336749395349317375389621448150941376903833551004670159984614131356308484969172469751828943473990510329009107204311492074157826331058087045245879880220796558104913177542474812385912033110342968746463685774456120517479346718548786025871136582503647495679494450728114780384157514899582441885941185214119086155091343073218785176455613904545485747929316474387416118913071579540003880101424622907576344873195506569898148903772396111398992078486704627340344952923103043410962804070673533943186147416537943860925095026955442748666069409028701435211949051669702800285732632872626201115516605465974035971942948352562376118680575486398138862609180521031044855886075547752069590173009647838638590241113031042300911498679678152769324423797139095827985780721499259582768877364816118263807586006206738475201110332562544707548639858735685661904006507102318918532419933984620092208181012733693485950346984396309959375480364312359552711360268045348940453948355594531917265823107584263131134612375336519105786435750386450060227008043163108133655337635819288262114497853895669537868989008268614511533691061308814647819493613163040338846735325755150616953249783531629677143894416549014602909450910414566270676073629278080680622607588867923503242681637840268045727571281351888063774632312996055835945985885266193676260915288382603116253847148388663235401774086994459330189605719933282418532401611751003846618308463209440984863808575973097374152188848392885915378493424065731941113338202997887269965076661265003413418325029636784495570295419354579963432836801888081588903435520891862584820177127193493878245028207919050888023003663518557855090316020270762080167323238190424535069899029055105016339767132483106734692080090748179132626933532745080999940150412287747574756119868576125249745633193647445725273467226164029361569972124620596080630956362309664914190778426436567878787242083484912822413090082657197958216903179412898937201131694578897338640081277744792148185247920159839537440763724026892117175435594)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [26861594155954623845376,1043088257112402748533627766806544160666670909697376272196694498067518352398978086863470236673,664272391165903886098524722651838063973379,2416739461273719753907621893128,63810651965122397204138449283530167310,222468326869541567297983504,2476109802223759500195002422289,3723878398533314149815147074578,264782796933714012697236500,308303831273901288814613525,34978161647371867460630,268409573888093128766493720,411048357058066173695497242,309522645611320888891642912,277153449070441320806481346283101099043,277153854956322717085961296525457658917,2535573237251068093545686012967,77103986340849304360926145442464535592,1257869190129599562512445379626,10304612958346393861710747389563949,84415389364680805606876328701983331375,2387036148572477422148150039602,696978715322273223973710376501422668944438,28485213877015359722555,291384330143556117121471556,24015571418791378763220315990955080,2416730997464582686614689027145,1393956765381442145304821456161420104307789,3763492480381300674281539540048,2387020430027524740010880668754,291384330143556117121602644,2971262836539134603908104983637,421299991583010010223768598722791647715433104463839199630376473686,23041728506159402222755218484008023,3921925832277013384419533460569,80427868072397680304756257846635304029,5174273840196140618334971227265175119138002014,82955899999,3060299007143878265346250642528,82955768929,51428221667700440360329908852215911050559538123659846348084324,37783490024808610927718,10304672454427731070294098092790887,80426732138609165279380033112810230894,309522350535433726526887023,9898816217095866442381053704082546,3060328028448395935792596391028,25476925075620123726895114026456183,2228553227175809090344280790136,307100218566825491315856506,256315296808249004001760379,270822406859797336212018300,3109858921414632362678089487485,22717170333585195676965467746669697,3724005349912121789189585638533,309518217924320449979716744,291384773153545293903959178,51428221655725991758058055738214846313403697402782432751948941,4107742508908418190,2535609509748563506628075197583,3451289532253270564831676299650618140312612334173336296829963627566225,1897366486429693614772606410050102645668434178733398254012656142859776099962229911,3451289534463006559063722777723870842947361674167671391420880512259226,696982703249649489134464017534816590238875,37045314008291889779869,231612119925494770512775097536652981257984622897013788677140220912623938868387,295012731672674566862410916,1393961417435988952411282937866738337584293,295010370201160965587342502,2297893588806168727225953850535,309522645467177112707241128,2416724951802412899960487548073,35126023839124121130159,2535592586705766480249178592432,295010370201167567220511921,309522645467170511610942642,309522645467163914541175987,35569087794527936713909,309522645683378491520423094,28042438110221288936632,231612341010567037782454008515972244519425023619622840622424280885226190050492,1361287663909043520254777381361671472125118,2535592586705766427472620459199,168822178809387606603971444087015478465,14929656121781454110424799922885829,9817300338970560732908300782048456,309522645683378489909810379,67797605706495997293460516603259196623,2812787161613437932002821412048,2535609505025620501427033478353,58490900147502390790198005455315539163,28272977366041141464049513869700100436593303420802622206707492460458054878,362693684952231313743910112,309518217906306064357266658,28272977366038730836291795974312005131324083833868329207833628019323737317,28272963861376400511380795507464456264126697238353209413401848567278507238,3050424501049752422387882267879,31288488311733822854377,9817280525885007812789975659812075,2535609511667114973284484846830,309522350427382521721099503,36602375944750834128113,309522645232919560387007733,2535573237251068093545686471926,2535573237251032038360120005879,3050424501049698372593137063161,24989077562165678022353925388408059,24989127097901136785827552086332669,188758245887610907264672341348112569600,555407955725550533873889756378362844353794,2535592580064145890017490769155,421299991730135566995162140647726627762825232565805775532886234372,73112570400034631188710815706995168518,28272963864675445174543785133582703989175189102434065719436487407443547402,455773889440793453876876555,222466703393909317098968333,31288920883831541241103,20365421138231644363140675460994322,23203690676168342795868127764092179,23203690676168195185877944975693076,74445774203715787254945616538280203541,25475914804104092455817591959491864,3783414369257986177419018442009,3783433726238289540885537297690,1236242590072362054636626701689802761447978099730355498,231612341010557164152459146118513847560341772306937768929796758863208546473260,2535609513438380730910772794669,28272990846017086632468368244510136526862727548885017425329997492906267951,696982703330798934589699265315005591983408,374785156793719442013099314,2535592586410672580881959851315,421299991999890700417173033321639207870460357920666965438370878773,24339485792427016597706669793252663,20284568800803837126079475362960698,93547479203727314449488581177599095229110697792832,224883226723241147033621826,309513494747086293048268099,24989127097901136677734560738088260,549939509884731427354822205739844720661831,3466348180898894686956422927689,577178715886279451109385750502753301632331,1393961417436008766705761641601685162562892,305893801954896804196717902,229723357652873638582654292,32617194543530491057493,421300193161346467445429544100954151206879282244860958502460757334,51428221706615112457852237708121340868494062499550888514196825,3060335274918953139165031372122,309522350427382521722148187,421299990822787447265275646010379642105321601423170294343225742685,51428221535984795808749468507126332006825056954921053837989214,309522350373323924439930209,2535609513438380704522493203810,44214974365894249751705042562472903095274088568168,309522645521213711166444905,2535609513438380717724418381162,2535609513881012525482542339440,51428221658716223171378558192480937017346733024199017356989809,3050406367162404153156858975603,3050387024349290319090063021428,2535609512847994848568916415861,3050387024349290319090063152503,14280519959915987949061865262421370,3070244839271966386558696985979,23041778062448813709110373809427836,23041728506159402168703226862933374,7601558050696443016214319091137970288889610540590601213316,1938474340153056681988588876679491552417158,10304612959555172107361790160672135,342140765715451659000354186,2535592584787124941598610724236,2535592584787088910602568504717,9087618902005669670419954672145807,302264220284781517201020304,10225109599637741990550980380364518357369782053277582628255,421300193161385380657452704018191028402525051104937369325815633313,2535573241236087292592080786850,2535607094700991528149591102883,31288416254140858668452,2248773312146818621128288048869790425093550,30992779768966032055331598674662831,493671858133208324219337674613453370904007656660679965088390714804,17363565088512509717354553282827702,3351078359224915384,1198400919546586452236937336253,374785747035484401603122622,37340623875897427891647,295010370201167567222085056,26861197825991664899522,166172485720110228386743467371007907269,74445774203715786664649797383481398727,550804898609266247932789832295062168526313796029453773,3723878398533872664338930374095,309522350427347328759076304,309522350535468915194992081,37783490022612004640211,67797524626382444011397843746247808469,3367337155682124784364033807831,21418937649326357709934685665236440,51428221679674157765768192544145411114580375605435101242365402,3070196483124643542324197758428,24989077542822274594695097619355102,10385792160306032874741118528525795,28272963871258066103686892929768823679147170455980048430034095843701069284,34978125583382422361573,27585225986602111447124855753577959,1911583752734730963988171494888,307088411101201899805119977,30507259758094297918360070739727850,478752777568851908727477740,3050424501049698376993330566637,33507511276721658901699567054591470,33832128924828120125821589575046639,2535609513438380711118757664240,275656338476170452218156529,3451292827882724424291598748658477867899162288125969800040069463447026,2525689059306924797475139556851,2060175245436675758910058468852,2268149173217337386396398392821,4090256657200949340478120760824,8337122987065711436386981301919025555720156362678714111484,6866148786910178460996685657205027104835057048839963416063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13831572744458805182311715470507220573124218893863785508538383333271544818921371758176727846099270060117937498469328512935089504621090208968754815275019118305617110907731603741068354751446053389587623545401867979235336506172311158834266883226452558261761834193039520329211958272477796675837675568669373287122538433564362712988206527834985761880833620253662769384015886215846161904193227154675278371369612542141767554184493349087268087049280652829774575323704883398068813473032247051660433057279848747205728061233562566510186113712923036931616707179485657979262242287334509506929026376695837191387009957826775316590823234251638212624773978269906875964486938590461421139489784486151576133060950814839335063716723177482180563599201697482837746614628159475669741973642889479160027826222734788301161979472812885250580635655156949471195393255788396551503817731231923875239873949208272030387860732451666929725623059183871075366661688510691932441026026215394840856580605148314178024137290463602825880599959422000712186752154433455485970457229120473567591504311132609673539381645702650989762076201559543749902294765043642983402757907313187535223498639504039161086511726810415185965877962552181401700963423525208094902537481389834483840116546625844224245370245133805493365521895491667215684597739985914639568393505124670586203619835145812090716052891105584200720570074931153016704972544419308264628844632514933733971874087879936621701560409652602407417764772508143326206595481417888923757896761075110615097426588586322870086462203076044997763535101677016774503453936718245782928945228296554880847048058396216180415649912467403813986461283336079399826671593054996346558698011033785838203325160443213410255181864669181901718502293934603582720016296691166270528710027023086165251532053914292042366909046368637114228273694737357658086900762941781813062313208425894652910332426978367635820249860764105562835327149571090361482175962195657454375878849064593306347372033830816082602174683850401461706163728284019919337425876701639834369820880478276807106319131134998098487487366084362234977840163423446893908507166597797826307205582140480254821866605583754265532313562643555497178349173402604819307772365595894990064392118596723751341406615974707771492022212047656548303296208762458778293064875608087652959192473084484808381185439534349208723541789085368496831526653328088905898424359325844149037324788454044482787570984485289235043596683605287456006169920853139810537403218098513506858871613097210719518960004867116943714264974786069490837566751368647464654576295639475194981121735021595528668328282232213390941724652944885906579284387897126446593274515737702126117983090294704396103619603044897941672937722292004403186895062334655576254995503443927071325277938466076174486354929405343368091917022257183822512595752281109199971465882678558600506557431450562857777605138603933114452356670785525907438340104201250357612543014529009852088136797953089338661546598988476632190135246309470484756186928856594673456064482270993219949453862360139159529822641951674016902251143934544501077827251500213300022450952424420320600128838632157006991499854634354394369114966061574675342769321065788595295141989772841724223651920952521762498240068811869091187379295073465118506461469032400331778150507474254995605856887521326487474976104521506647314824607302834845836409126491182747327291083482832626828303404945390886424348706283794770545526580339751802674681877936456281434173896892267899255500121123515418469342809771646866143739505358224045496856672838982168555743830815271186241976517553121768220329231455303577173207449672834346759877060122735990030139562890456251410239983738107672402562158528420014435591504212881456701609943088184856465323180391076744393422674332840)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [12489468219446551586240681779738439122672031235,22717170333585490806856248589948420,2535609505025548419637296731655,2535534551182010439466004026891,3050430544645670673623737472526,5709682301696517132684382637595283649372755476,35422018535405181605398,3050406367162404153155515979287,3060260317385525874907511395864,39881383658228796870685496806610441753,309522350157142350796527130,37340624060618604418587,326708294928299440483630191592222973531676,51652612997558112589345,421300394028652887845393233910880546658560253824388017080099051043,37783526058003408852516,309522645467177113512547877,442483380261466868974720550,459410703171512495842432551,308308554216915279507199528,454574999820961199659193897,372357417537512892522468906,309522645611327484350404142,309522645521233511772427823,233347625940143951204357680,308311652801468337530279474,499298908349725261288805939,305891440501511969968035381,3109852876490368361153159927350,2931588307957733810748174931511,3050430545678850488933465331256,3451291182378069026368481257980938764264776746105577123118700593321529,1911606726310196707220949702206,3050430545678742395942117086783,1109328479248702872074074789440,4248756508725117450018513262145,3050424504739029172934121657922,4090256657200985369275139724868,10304335654941447557899518831367749,23122858178429835316226752189699654,10304612958345950833597208045688391,33832257685097987925525783196243528,33831970449157917228006705197618762,23041778062452503310179474363815500,20608176124192823071773857920718413,9087618921352024811390322480584270,10385792185695245956060604315506256,84415795567515960144007297550290392659,166172810535768285987940306368754325076,236630168396478300087043061359214990933,70456386216586847059251190246918002262,67131287827721168169719828957738571351,59819560017913150879960194246011721306,15612209517943605191394862202922440310777484892,15612209523925131172426983630989572082039035485,150908519295942633622635095421118501153317639132766,1248182324174529051580930222212465619796093981994128991,1017711554404873293105251045721857102048736365873600096,305890702577699229794440801,658865096222756300276205136945853451867747,279812960034517467256709745548062234217,23041728506159402204740819974919786,1198451699891823006217954694765,2416744297419774144188359546478,51428221667698613349478774032384417595304333133995107396523632,421299992220591001254814766963466250166835089264418420503810053746,2535607095586705494857716995699,2535609513881102575485661976180,279289906552890390252820127,3109858921414614328486222698144,461847149182795861154797219,4732914998409410765313405491940431907309776381919142155950,3070244840157428127491186431677,150907894869622587603185731867889738111368883312320,2228535090779487476296339363521,309521759915322405422929603,430393531643407235837728453,51428221709593652794732617855258062520464420738646581317211847,19797890041790804217986280237176522,249915472354366362556273959669354403533,137752239000742619627779823237392694635347325785823,372367009952535204732901089,309522350085058363916130019,1938418523693103515270380496212275793893097,374785747035486605189781227,10385851610443466391306522017339119,461828554846755158048347889,14929656121781454110374215408588531,3451289529641211518381791832652418522438745289730041287234430208218870,475121129304775871720658679,37783489987422799664890,308309291618191715114620669,229721881895328943919568638,31803828511904716340441233947301631,23041778062448813961316353404704512,61151628056158386069895997406646703873,64474698045620675752155515057347565314,309522645611292308568741635,2228535090779487476296339298053,4169484819863274087598871451398,309522350535486500937537288,10385792183276066169276841876657931,379621450331966117467985676,3060341318957683344359503992589,631635859755516942799583328910709858899726,309522645737434879845340943,307102578254860852319524624,20771713137710154799146068446353171,2047307549526969251736977843374402010093332,32322569069099636365077,116070898748993955215152919,150905753736704127701821282953430936052896224909086,2535592580064181927614629779231,23041411559657060924858603296429856,2971186667866800910915966474019,2535609513438380717723344639780,2535592584787088904016773519141,473913974660849086315435814,494463942418609938515957543,33945288098829181294376,10304335691209517672548142758532905,3793203037191682791815397775146,696982703330798950301011905231397888137004,51428221709602422295200224218533470234732291492116945255700270,2535534550886916610472092866351,83492837172,279811905220486822755186775288039216950,61151384419650298246720488980674385721,10385792160302638583755159471167292,2535573237251068093545686472509,10385792160301605530009855668819779,168165597824301744315210542436638365528,309522645521213707139389273,911226636316579251469062346589,309522350535468914121021279,168166896056856636431974375341049616229,10385851610443909041100093496530790,309522350535444721643165543,2535592585820268684139981969256,309522350535468915193943914,1633525522932239720116900512134971477301105,51428221679665387640879723946137358959259320769374356058249079,4248721444857843329249409636216,168166896056856636874750282902677067641,37783489919225695213435,1393964737503003118468663233154686080358279,20528027078147518160488147792009104,1633525522932239758802526739803105067898775,93547479546852248908002658763006473169338884265915,51428221631767594257593911550155615679129662353417545716176876,23022635598858911324141,3050387024349290323488914839534,102809329043805317339675417134688306556144773656076330993888432568635042555953407960987034151672977407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 153554522789975976330855797449980676627690745775037584315035266484031100222104293076581012649312337235864493976796301630516718449455376880436420602084674085111504031460568902838199240942487155702348912471158996982856099024117114238141279141121614341449953178695198648143152181304984745636674131057772978395697056970760872080353007186960869496812363202503556034306440943197860969300451264664292784059071295608792205452386919153419838483225230605977341179316002283492370559183243782568692518899066908579539953565733748878830704251379768129272714540959093698051249729084891676415155734628456255253328421541609420768787611345103739067321861556154757701381599954831989916818158953255428874928954828366825942133814360376833325872456407273547710714991066530036874537253799379283855810140970140402755855806355648097678710976728948874511249343261873202648094627116112682082707162037071305394193122456718395804425946048904425941295217358067102748645905251882595072425281914136703746734099984393984523383027778528037313645035828938837187293294002673309733990946386270702858916105023587691646388320392855742985291449603843341640866575296116101669675899281594928815085148512290437332259293247639365698704913589022886815367157573955839570430746707540232729959362167701832139824133807245220884692501626482486292126077950983649256837293870940806478411502011452650763597497645353055593999231046653578778830829939794853282696439791011773859773050487913025882007807022644850952401234000709795206506684705955732729061453109650158568122277620322181367097739530489413268739134138159368622693374597887374267863150474659440918493026780296567389671270398177731932671986200364980250428747125490442550565735250530466941293859310739915043931021427941169747037496768667328275540546343756167152487952450217829441312601634424007980522794278495399920768589323765853979290669098537049611162660713445402869864290372409073732872109821125048419382099357063995703385534963082445216492506080815681101271441880685754835096722182007048392620195430244753123038564509122354401683297329506954617623771990022659418272043758019795876376243059531083166828963997723217724584492302773884412179959050174275332305930528576654148709498309682083236070267301712453755323774454140569554460657918116131731279056861640240034896158822216513538207694507357512156898867918182228272606454158655857982254760213715892311889752170057874353906782428994659545350088463381685640710684878473496408127768775855067712704258150649174949973285583848941964227299994214173471510311691052715274353027531347492929955621896668174319925832720073257355045471236749837141214720848891686674323808849435275053576473389615819996636476514951743614160975592286648341428178034312848726200198032075748656669389002572431786126987353356492121943945980396390862442481776058845826420153413786926178125089957753183311088714514935823899480431916039944094887092634239843121480247341951749982440228110420164734714202777910038367222717268552522605456368858928001196898047511291145832854751193093883603818227531094293022368667963869826356620654932385142897289095451040107554325131958271872662129868187200904724933280892243241922622392875879176512050863419246712311986598180759929636944445050253267451757210187498862730896312003523728677331816060208242352117249724887789464312500323385292193992052208985091418888749195507584929542086453231529424965726818859917845398690476320752544107792959776)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3451292827882945154548835807581001179679408184057493669188341029312535,2535573237251068067155528161549,2535534551181866324276317559054,10385792160301605530045040577779983,2535602259293131190792571590928,286548479795708716500523281,2535609505025620501427033479442,309522350283243142510418195,2535592584786602453677386995988,93547390017165154511075278636058047581826324994326,2981032154871261537313967446296,2832594207260058843005512522010,51428221709593652794732620514768868149957248923241095814879516,3367314186239072009213235206430,4090275999424091667344141687072,3050406367162404153156858845473,3723878398533872686337485445418,309522645737417289002293547,3109815400085126236027799542060,3109815400085126236027799640365,3050387024349236269293706844467,4558194811560859957,2773169452988929417928004311354,34683914569881133914427,3119711666549271614484414110012,295010370147117773816502591,421299992245101962135469781817691836054306977361037803523699906881,421300193161376398268166660836870442324127819646772080349346699587,23204007592449162097017086804531524,28042221911050895464775,3050483746679072905235707631944,51428221676679906420090976381659350662763363319846687657597257,3783299521305104727055732283723,1257864358263297914518566246733,421300394028652888209162962362734546952546179530473110505287752014,3451289533056739598935620262700904285790489787942443564503180466624847,421299991828203309354541422158680642465177927832673700254670297425,3783433712218764044851245455698,231612119345788443848151474641379063289019005585905551021029675224896301570387,231612119345788443848151474641379063289013688186976221024555158133126734158164,646734719248769959362711638209555350928707554355982446201025993045,640152701019485135194091761479325948908776610893448126747631556950,659898755707339607699951391670014154968569441281051085107814865239,666480773936624431868571268400243556988500384743585404561209301336,671417287608588049995036175947915608503512672050546347123336976729,659898755707339607699951391670014154968633520991111288079896713562,640152701019485135194091761479325948908840690603508329719713405275,646734719248769959362711638209555350928771634066042649173107841372,673062792165909256037191145130472959008431328206119724014603737437,653316737478054783531331514939784752948638497818516765654420429150,651671232920733577489176545757227402443723470063931888317278624095,1897366481680698932004056880262177286463725366180584220741616595718004594136815968,231612119345788443848151474641379063310799735524876796595688589883446799767905,207399332809098958064445374711187398078220194791469110514799039532551126356342948883470690,15543226217928285650977233963107756330710302943750967124054190830417380978586399414627,154185746513251787353819474159477715333986092688647850782648011159447841054171829129845093,3451289524820274767997137824317500939041867265846850753444087076395366,421299990822787447265275613320007438847864841074742446298141792615,231612119345788443848151474641379063310807711866506232497069991017397453265256,651671232920733577489176545757227564792135605488848350652417874281,1385311794016627807178595873619002928254871663500915870803989367800862031168172915828721850730,82030447158342829628704103058070748501091289179854522048041911081034499855890962618149686088709577068,2535607092486643554375071111556,56377825827973983312261,3723877189607782855722345994630,2198814858282345348292493908359,183777976978065778931407240,28272963854794382233038150348511768279250510853871196041669696517610936713,411048357058066157857315211,15543226217928285650977233963107756332171849182574926046352800515539975032851744823693,1897366481680698932004056880262177286463643693758196731601399355073461580258810255,61151384419650298246720495578549459345,658851137381501042017714165458304762812827,32911838045551578388893,10385792160306032856728919042070942,30505942512520507732433790361704863,3060305056791571720208559118752,631625222361400860412625312357990850501025,5174273821584839267129660755574919706605918626,5709682301696517112872505862614483629014391211,10385851610443909113157687534590380,127330109177268516052805500627185178505715775134910696630811903106126192555658474151942573,2515719046891646965199987906990,307102579966246305322768815,3723877189608089100496201882032,10304662521891426120983331533134257,1709784646780773366659653855012436197448114,85080896283817785163665322033730820531,664292329748109851069134687919590429301172,372361697218184384223156661,642511599809138600658772494793726065514934,3080108465919231488580385446327,1236242590072362033366382571112953186400325769807600063,31732093114755835894208,411052931922660649335396801,85080409377196797426483078911920740802,4040782583748739252703300098500,10385792160306032874743317551552966,2535592586410618531096072559047,3367314185206000234111855008200,20771693319791555742423152992590283,653316737478054783531331514939784752948638497818516789847702837709,64474454409112587928980013229250779600,162184315222353895374032518914072779217,2047364697973504235706489508288067883637204,2535607091896906265157354625494,139584067074203104845741877975860843308465526872536,2357250631572120734163748755930,302264220284781517737892315,22717170333582096497840501618285020,2085376634133427448864734889298414429510115,3070215825937757376390993779173,274490611761449387114373338842778409449,169105443605545386618480941603882193402462077321094671228044900118360384577553126819830252,309522350427382523064326638,274490611761449387114373297056504289777,37635321559668350360050,309522645611279106643565043,11419310155558386279198849672664795923077011957,4129914259935593995654153411062,30587141479201287606885084151323128,421299991730135566996054197682245945164967266735392163449523313145,1822452069906183584194627410426,308309291618191681019156988,231612119345788443848151474641379063190995748973090390751466846346152731875838,2416744297419774144187285805567]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16871016913166343951836478432869558759231925510632013759093523137184697202611200409281001789285885629752546776326820648856922283989136905667494492140020527031138914322208691757192601305977737487457994015687156070532037805096027032654927163309916799345253783684235377298857388065731531639366882593045482768265192393034187580029903207812164298430764698081946942601610927786546803090516918958332082586503774549524154565026860590223726123802551200232372220444443945040522901668733285299781511951225664050433229541894144573012223971915367581166747806270106446624923993667779758231361533819343395609002528322423269808292992998972419228000721344526705094818118870791826878954599422428593820530206942675943619654799645311463560744698514875729625702139778757992104379673565591118720565794347174864460381432163864681983339503264946682991900826217961108945025349934204126222400459399831398673416039040453074887647587835905418853770213669804746854461305691519992160482181196453282113895968930920410874799271965604260830146025466530240183923602497509574676567914471872637681860235119092765750195253613560784844028899473381497179209426122712104252242653373266944039908505524011339570423968736070149660775669132696496999839402825372887601269673142334296876480797816200854247253976184299508882685908590777851125839284467064822606040162510894615701184673092618811631029767681707044546434276408367982177807224695957316349390508144268323110741919447823294350804305972582727913329432532362860495223779981053873082979353173846768868387137576204251241539222385723394496580150302532830485314499296342824525454595938993217873794232799904706446921869614288868606816189455962842735121952951107420113093032329540293508522734816628538441595531560909145791594777708755119967550059873046886790424727541219846477427062553466974788381334698542907286843737758695080104690180101504912339532305559419592008958252233652383012511886692114814623113704416710095996714045918902833264735518983973033284932804166263682467781928943397743335565569540169725625115636967614441626704207588808482200445390537429378311134088315635181330688103152512120667145964993774566203810379449059519925693561313437397771984916813859024004885771757507951623729448282958943049570661246768722346810841368184722856583264337568872710621309891863837340750002932472458802055875437357537997504673023405241099589214803793394220301898648409374379718399584789142346459808140440390654892046446045311532526156210030261450729751580197066483523914263752339403754715468567135683534107201277087101967630495077511290354119203666455119193876737162533549960653309544561923563077346108183106473176403805984016735086710703821183354461736581535783213942201690098183104512246747626092717607953786457883127855955528354633949119796137729288040609477007309662449577391063107938691767471229201246866642091633220355987920963883174069651847471869145848487277179082447823589359649777496977225600546240650914063816987468165940710436321324765164836638550592734956262105207545600461647305242420680561443862693833020620424073505419331818794435914857167044017883056685061766413051026675807248519392222264675663531760013068425468868383133419433914175752179279062712279107056505941934324682901957746643294486250874592166471811981061402878903729727698516959981278703800895321680525775272555291118302487220328197955938274886062720435113448)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [475120244689819433395427845,9220421119245622115292469123201756593450967826067097197080,76735950926670308411697885165700934310487121417098577856895513,3060342537476944861391972243996,3119749143987603480730615814685,2535592584787088897419703753248,4120018002179374759667707976225,374793864665728548914567715,3451289530645547802031432962999965049885350456670011788142412744268326,2535609509748077058486101318188,2248733440337309546491374829143192973842992,22717170354137377332263135310158386,1125519959678420549609092000493950363319481901222992435,309522645521220304209156660,6277859095409381444669509015534431456623266326801670380085,37340155633507915405878,309522350517419321306487351,51428270755450792017720088179044734590267446513328560958511672,2535592584786602458078922709561,461828407164722774384024122,309513495017302269079624251,454574852247034997724977724,4129914264658536945875050863165,2535607094258377719380438391358,1822467788303400159957789874751,1267796893239991584389442705984,1257893374253856096694876150337,10304662521891426120934952484346434,7302192384999163925776390898784835,33507134947786305012361049418701380,8276074915343749669611879468177989,231612119345788443848151474641379063289019005585717374463061444711115915565638,236623354943004590835308113878462896711,71786750255154611560057517348058438216,84415795567515961472821514555293178441,249922448483093774197918239283424664138,20642754346380052077451286816880150560362036390299816106961363952015936129155662551627,2248712171553710565360928662068665895328332,8609111332312869395384153244458934500662680141,18821502259918431073464291279233119547605724205157208347481306360685883225159462165070,18421373885451976025779508284618478049950407247,154185746513251787353819474159477715333986092867151828981446793783021687901089918662515280,26861305925578472135250,421300394028679828436137183542602683056423231054663132769678694995,4090226434055945436083524835925,28272963854799404306778250537719551541783180905858883832644155809130256983,9817854989305323991041999526206041,9817646992405739255553899744893531,231612119345788443848151474641379063289013686807752551263616150479729018051165,1897366481680698932004056880280139507407924621670166452280196516898867325689862751,2248670961509706489121953486469736703072865,309522645611285702908025442,307094018911567440793737829,2268149173217337386396398951014,307090182457185464495020648,84414172420100960024646239719670454889,421300394028640911569735509432549652844169164868705994096804010607,31288488529444641348209,28272963787327690899432553056808967678672378478342174706136267834395925108,170160981350517068493349113437782448760,2047287607698993388079977440638156289022586,3451289533056224596615307851011441994587011651964136429607286042172032,502931885031620164713224833,309522350535431527503633026,85080409377227024261376313574648879747,309522350427358332196887173,64474454409112587928980013229250321031,17038460866539461556807138773021183730405579400,37486918601672763349642,692819290259125444278353699234903449453031451748747202477338204811,290169057346870848591141516,22717259503954093552173531802114702,28272990846017086436237094150679225434399857803145759818086985960787450511,25477222246514202538200337923611287,51428221667694593595555248490501929321771063516564098748160664,231612119345788444250204804659274141372131642247013891939297775176999096457881,34978125583383227964059,10013482319133646194910168830330901916637193820998671773607817299416397435530628147928846244649633,2971186666981141018193452112546,70455412472758985807693058785398692515,309521760131525973862292133,224887063087562125901208232,1802636564730466494972551666345,307090182313070274271419050,421299991583004019527932758486171073363338380685580815506248997547,220050179217480691693853356,15416473547005324375427447540619951,231612119345788443848151474641379063223679474062714203779271254559174749723313,188614861694848129923717812,2535592586410618522291388586677,2535609509748077049690008296118,307094019379952814336547512,307089591692989750501350073,290164630128293158298753722,2535592584786602444881293974203,25070019022813980751505098938030781,421299992220591001254725558534830862342093810781604281258289306302,270826244233001597423753921,309522350157131355680283330,188755243744327666796628100949362481859,23041778061239888141703923252992709,3109852876342722333381017639623,664272391165903886100738620193052010519242,15166216374763862587241905415822995411601857227,421299990822787447265275646010378911918766409859353980767897656012,34805575632566782554999779555318477,1393924860663931857702903235233040368835282,188614861280543360269818579,256313525920782737069218520,1263279692931679371526087973231215791348441,51428221676679906598649387793841812280943310259925963286944476,309522350535479910310222557,421300394028652872497797342714507047372416414069140632496460176125,302263925118853128750177022,51428270755450790099828774527805515084257595719283739205212927,2535607093520453959427827047168,4558181610442857218,549936186327894802680859423265760572119818,5174099594354032917807671943572576848312834835,577740738759210812852592736577330068018700266103184149,51428221688653258227112475362553068390220019595946956315597592,766340219020616945754728712339466924083142494206204760,25475964284228668315058909844970329,45610191050385587859428352879810006264005477578372136017836457840849197931,270826244377184972400434028,309522350373323932762282862,23041728506160583048569716004264815,10385851610442729025953329240054641,51428270755446405594916785142688800960951375901612945144454005,3723877189607710771740029983606,51428270755444944093279454239770597276118659618593289211911032,51428221643740215670635899486876589089513178139369249430739848,302259497341767516307954569,1279385923247234530692636697821716469304425819916232342728174812686716043042320525401480371088,170160981320802880477821166983538056084,1350402616338675437877422097699664854391705,32911928121942441040794,19797890041791246993900453969009563,103776518652590799253406737042816103992466784689054,22717170333585490824870647099399072,598938176717083698697919056325898242923426,2535609513881066581883485035432,421299991558484092700643345756708647532601017119937948821700909993,2535534550886862549678203378602,309513494981273472060660652,3723878399419406447471489751981,85080896402675740247755807804422822831,166171187616185033736987188357063646133,2535592580064145857029725789110,9817617254039059761327089031879610,51428221706616208584091128910033653993811022226298610426223550,51428270755454080485607063505138902963999164630490572207332288,2535609509748077029896919751617,2535607091896960301766819191747,309518217960358054099688389,31584104822205691108294,10304335654941447539871924840078279,3783299521305122770040470870984,1257893368645937763517066943433,80427868191254431186042182980697103308,231612119992909447726224544897453523945621573585922332025903080588114279177168,18256298122621367925345027650788306,20771574454571847336582541229398995,20771574454571847300551545187179476,3451291182378167147997869157572542484726171182573043059407961737042901,309522350283232149005573078,4192877697313369798442044583406053809145453531,309522645737428285191494620,500954137036049502311660617508715479309279,2535592580064181927608186346464,15543226217928285718398495405282708306763595981830162105703240342641212612586228849642,20284727257128865654763462301916141,421300394028679829532174208559985749157183874649857608101498625007,2535609505025620501427032955888,22717259503954093588206726867983345,309522645665328900048002036,421299992073426532001301422794781600281725670651158853387160034293,2535592580064181927607917911030,9492781785312724356031474748300280,25070019017977687357384608017161210,528176726389724575761953505603520090119164,20771713137714140106582093163535359]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4727261895692334753672371044435440187461685158495943850326506664577152762287938976773260786416587753338746597905042294354979201547766265566652565229004945009712811057264879236427348526913894578132769694174972740519926167804674465583960661411742892150764562142137376605373712396547412853806044995134569867893635588083150436524238814092622820224143980737412122227226034735090292560604236140647669369639556694380051840244400582553854908009981999494810386173877428568850547389748197190092885698658015884385241269792287817734237880331271443639571827222439588135339183495543137930581944234542931913075973742493644959265473984638260260580369237863894030659743997993319568540695112033961707806123683915510989971315659891721347322759959335819622398665213884832044547617165993081441113525056663552281407308680578879784592564369810913721667283297822654122637656601314842149529726904525720673057761066160922985821737791373619085105732974209273370927992349480150516148008822957155753060106193802261409248385964776195328742670392367900585367251513122019366908086798646443916468956253019280522983475869126484026118265636247234662291634348205714994813140693967255887796161371454820426676742353971171023198557580105054203326525152429446056677999776156198980109019934952697573005909621683331147012285956999653300116969699468351252232044256581031023514158214116136572256311654512465065627504716715387682434144631728564585442229660921219563288089212155497367184270346714562054673335429043040526799905917672743432950938203034350091500798334190872273909342506471235713861140947578292083927401036101526319940393356397389451395428221725264388610262687428272947979105917663806070819160247499363418712064578106749801262863003268856223192479566893238029803266574420425777768954923706170475571407219366184357266531530558155981867276468118177781434161309738101035387164956095290140655531280051043438221472714787668916368987174462450047961784527382375877277370301965736547224725365389903004538987395974932701489261169234397381476923552824882115713239684128093189208208817544818333216410872566362739506817702718097659282613706098326434058098225126172423503594642149554602934394168289730289682925531977798970866786770548019956340881325343242025931907255497712500336787543692876627498170028575211557149810185847635286681523097305101483603267238068521766116528369295623105898534525569634790678419958262126538833852521762348761332551830908403191177386834531246457463723997603746213551511706383089825688143768798299280398696778014349221751870251855691040358492064307536848061349583690092400732505474174408088670969319141503183194862033187063220788570398337235460198540061753800339365778839244766042544840329680111990396586445158864369054543790198024591763279636466870963340017489753656850538781375390292566093548234841778736519543500165146711011588008957956797309041066041653624899427295183668500765470123986223494220383596775695165822084507576619017762973891539254188172453373999629666693316111286905410427841554573338745285133007434997314207870734699916816077148586286688279312961206598776184313374811631924212712055039687293687751744917764931632007769503218492117116824003063223735431584205791627598520699401836771200202405276280826796179117526799377420597564366732623581296209752458232178033679073372374772594388490564802152089945990092134164510389484607786303066501068931326019411920084121909834252441723553470025142000817306186784342044964827740972525901406258594984168878912337124163038088069125774385557694579994422522117839296147672943109329411794287611902447070247615889180602943197240400137493864042433345965046966642051377401426)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421300394028643904358598300195520261077661118555826305103321013250,64472426158248702742460201314458147853,2228535090779595582482363751439,2228553227175538874366638169105,57005344066520614959630067741833998433090504760339,34156647478486546852604745595624468,921985393516036781108936985005726282421094778296998935,373576822332854843019664408,2535609505025548417440689429603,93547390017165154511075278636058047581826324864235,3723878398533530386368936189164,2535609505025620501424885472493,3050387023758976494331505843458,2535592584786602453675776187701,6277859074216894019622737368066248550371221386381281893687,421299991999890700417663676942584974036244081755320811738742824248,6277859074216894019622737367749325018210900073268416781668,479174069358306724394671279733439860448687,51428221679669406770382380605037615542791903300010833775861187,3451292827882724436275913289841812819176839906904736749469893863579083,28272990846015278385717062333370285515546541301847649760489985428796906996,127330231038771996141394485402261418672241897365290487833262605210362733439192467384344063]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 36221190107601018818916099230515729260927827981738104208721333657174481300518895741714550813816138196688021010474158441430749692594211759149858956307612847611441937455666594899347052104866463397099692456937634069554959904706213540361336372736439019859264188290681129152757695619875155396503584961979757795372994470949084629338347648382308310775188322087515908123471250967517535694932373656591812947358851767348810005162564633751106771934580959783720891185678078020028679703140370164610579039834565446954570880905019866422058127240851345703246770176532145991917131500300559861216799127110981433976303398739011961514430235018356591687347087740569121122223663523782396095641853744000500579360526142448600177487327148515728402463008350242592430514976655187487292275033190197349911539111164998199609001594505302437038318064550560650467231086078160487488988023726238390200199150323946670363238494941653329272564207452488386064885332574561599137348357283960329152287982098461352627924171246633040283110114271679788006899484482168534900378649345146718600837788436165009396797143151427860106159139377966396983273401317773541528707993072058992104025632644106226943358907557637037466802231481981248679869168143066582365431593947103324489115994294357087522693673951915130747053840159475178170557851753726810600866880618582019915252297410751174952815824759829496765588423557966421604312309894169402746972360233390787048111900177467475965648640643351648003577240985585856524125938929576456007477147976269062819510886660275298810338861327094292408826554424598224711902380541720707438244637577338960430609698229533281150028485200530013542478882543270733249494556981847302463432163145482182629441354114812515084362234038397257536078381703474012643959295873444462221411383938945706180198418411966363883100409317536662484337127010480729099356257142837830583058684401721099465018041085763880401280960638675988029297631628674551761043432070275230447279270948037375494350060588060162546242092389789506241830940728260949044033911565439987672151969496484536750202915900584065814801044680163258383290978659383904676440659340927252306647758270639995656165266212658119097691311406114082599587125248205671458617209664820541463734251701995692542817852472254504088788684779609618439835165411568422942830907813361814272859511121589336509581607483944354970136053388242127069536037083400801802402549669720107632518774155449241178057980831124572682444746367275675193894585654813627343201753459467570394842101680024944079740753694973923981467339294890666567995115955215841005252326203446340548445881313742442104799532220895646757768918906844324185704865322531325201035956532091739312297915172223468383921858703809767942047282975011447559503888225979583841482998306288996856599177366227160294239049044598848326172651963749840026843721714853767127948762602314301007043699018869)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [375988474677028271747276304,3050406370851734953498916986443,3050406367162404157555710795340,3109852876785516261938224766543,372367009952535209028394577,93547390017165154511075278636058047639003078237778,2535534550886916610471824236115,10304464406750605471758573379034708,30107896884559181422165,34535439787401395215958,27451890063096927395415,275661653156333624854224472,34535655960183508999769,30107896891158667107930,166172485690399667443894345171471867484,78947109283297114180018510523627362173914496381345513452215906,78143640261167619042247529477456780872653394884454117034565219,80554047327556104455560472615968524776436699375128306287517284,81357516349685599593331453662139106077697800872019702705167973,82160985371815094731102434708309687378958902368911099122818662,79750578305426609317789491569797943475175597878236909869866599,25317301368298212654351242030174242929470238622005506654638554630438369916545770069609,166172485720110228386743445378624298604,3451289524820274767997137824317500937337619903646416748497564223577709,35422018535405177445998,79750578305426609317789491569797943475175597878236912823213679,3451289524820274767997137824317500937337936825969503748307649882136177,34977837326617988734578,34978161645170424454771,34977837320018503048820,1263279692931679371525645197321452721184375,28272963787327690899432553056808967674682098263316698089778667766864289401,1897366481680698940234191260053976276214882381820655210563708358459724272227491450,20284727257128865654763457466506875,31287857904560194231933,2290135968987747617317779799736470312165400557472357108755638014221251013516369556,15659694097567212688447393966235290,3109777922941762106782305296027,1393958759223435822679073894143108028833438,3451289524820274767997137824317500938555049818859511524003344911965857,3451289524820274767997137824317500938311502413435869574165166148427426,28272963787327690899432553056898219674748115432366194362545597932710207139,28272963787327690899432553056808967689306608320604214981119516374519127716,28272963787327690899432553056808967686646691787568993715205611247903055525,1597226198465771848060050426708978527080175436014085824051441714044978093809233053972341431974,78746242027764740395575765262084716848606452869473469661093544,79750578305426609317789491569797943475182829740587715183156905,78143640261167619042247529477456780872660626746804922347855530,81357516349685599593331453662139106077705032734370508018458283,81960118116282720946659689446767042053651449224915804168298158,80554047327556104455560472615968524776444521605355860437409455,78143640261167619042247529477456780872661217114681671184457392,78947109283297114180018510523627362173922318611573067602108081,79549711049894235533346746308255298149868587654288553874464434,231612119345788443848151474641379063289028975363751698650412805565324309798579,3451289524820274767997137824317500938636060586011256711575635639803572,231612119345788443848151474641379063289020998940933221348197584483657420250806,3451289524820274767997137824317500938636060558204782070649068489973431,2297546662587699105647496494047011663526089380511867588411899935336253784892513976,3451289524820274767997137824317500938636179445184860081652219797479097,79549711049894235533346746308255317967789990868334251404074682,20642754346380052077451286816880150560362214796258745652249058614782966621056327098044,1222348915909868920277120218546252675370751198852376925487904983924481130631893996030864268997,28272963787327690899432553057076625636338064397400343274014231907359301319,307601010000408471784759861482384064202935045813021303817053641791487573892809,28272963787327690899432553056808967686647827770866643551488996693055708874,28272963787327690899432553056808967686647827582690085583330527308004237003,28272963787327690899432553056808967686645312563899232776197957850186948300,81960118116282720946659689446767042053651301849143588328742605,3451289524820274767997137824317500939041867265846260385576134332817102,3451289524820274767997137824317500938635753549075039296340895923085007,149212514149153920932265651678009359786468652203659292662097895208676320904123530231291601,3451289524820274767997137824317500937337847701541410908423318094880466,19064335871446647207329224017586059410936025081815467069066015182400352113300936466132,51428221676681002903267014005663245130607351672220872410046166,51428221706613652562004681358309688191184295158444571382685401,28272963787327690899432553056808967689307825522716698559426620345716874970,309522350283243140362936027,696982702843813119293798148591810379390684,2416744296976998177245586824926,3109777922941762106782305394399,4090275999424091673941211455200,127330109177268516052805500625778837970831913823178017415971607763761242889685822819835637,2535607094258431808755455008505,2535607095586705468466754133757,70510684550937415233423209538836258510680162526336656380174078,208713946784002256839533280177427554052,28272963787327690899432553056808967686647827770866643699333200449041932038,34805288373654612761776108930768651,3109834742898240070094595464973,664272391165903886098524758687232152706864,2535609513880724259922824273726,6277859085909977613941816537180744615459789129996809183112,421299991288681060754498375839503141963918419233551623666311536574,3451289535265960566899919518208122660334262194563057595632287998779380,3451289528636875240721019036628570126106540300818887756282356839718909,77466545438691593467092854721015261407703733149695]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 19814212795904406675538198200381239024845795448620644196903961235880192116677656695282165455469610015467388245630330022955189029583682735152979877293067622555347603972498471868025014635546224922132203102162473764811683823608453174851566634645103812340287090448715336663837010936046365471893992448455263556008309056110992703193596835709783893894859004986193008742363931228106458692525564746438143260070441084728845588235067616657173829463779915567630354752544825017606183274029473623691108927645901779960846368334326989955262141684923573333198071099510351015194532271218101625569991848853896877745844570961620782790319724441909145149286789836093788015423702059277641684370822353584931284712354661035514108173370996991215905313220853583310529828158925741399448252345407299571392622207310910975030787072802278236368417313266107288810441903518286822231555470547041279004262923965776483553410500830652717907891828696829679881084108481759362772804644398794980601246449991694881598900753173210667594460807370408680448378325725491819154643851682643986159012698335368706700136371275509545268260081161448748880024317789492507467201183406801468525529117917180976656835750784234039858504120073051533988990341885983033751142054490492849294544714138991572689601169060531100525558275937595292344778338302066603398668043383033120337455337401545544285515790442041952182215388704862433539843360328028500361491702761498337207842952801606236996697016067943963408124555124268691031873653132696543804897146329803892089681306092406203330506758756330346739939223790328910233119494392066971000345466950623507561143840353069341391479340249031925759071347737934312515450722012572913172118029196876208281392552195037203599722554673023988659614542295085414754661225535684749555117672252811023902750034277444218985163076559208283772205719295151875849819824411838248087128881621879472330536371024398903497105646704007326505722136519876689270375744794389825236532607703960089923176244528675697007669363636613875759845131831728673247237013181587507619884526850048974419437179269557981297420397111279534019521970554452091751928385864828825753639272882822156669042706201873880954105608457834547245649060018288228712489870583288841917975838477183500718736885426023923832075390529890324292577087181593843322671890019011163662237230036268277860969931213102143295503771905295693968156545697363048904389389924775063729953991693543611402663522985040236228987455735662666456052646622704484103996162245800501309146392481322426212019964983771481392798629674755373509408465122431689415447923164662816375619015092836102808507668463288922526731827662095746417844372887909484664751014694849524020694662880193227475907516445348319417746945156931616669294374429687244095761802445345518997018250508772017035402080538407448815597707443874748250663853974608915059767929002853116958898656693073429060687330539869983076086110016034828761049545148742114354185015350729641238130690612048170488720838137289802357200005135590527867585984201763062941600992425590476030196976061551607360188083007328924827498019987861600768227371253254356157809016922155484381773639693102474977045103717381969776903385076347803076925481325689832994849489847485001568912016912923202830756474211498828911736570920433167637082516091618067687629118865801348)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28272990846015881085563374801159026312705143165886880355281415759520505861,3451289535065387607383170707130090446780375105533415923441713649459210,766340219868072489876984838484237214287589173846515953,28272963787327690899432553056808967686647827770866643699333207046380298483,28272963787327690899432553056808967686645150235297761215369410070563660020,3783433712218764044849366147317,28272963787327690899432553056808967689307825512813178245143619930114400502,3783298311641217184497502232823,664272391165903889725302217531119676825848,3050356800613450082207563686139,4248756508725117456615583031548,421300193161406332745014682823220518920853014611397750220775661823,421300193161361429567505060694662882871064414912504600051865526597,170160981479276131796170146674503885128,9220510940216683921071290508305798694450446415355091493239,170161711596495793151819082650747314570,2535607093520399826047108718988,127330170330356448002370983235737352075657762479756629100736003331203010011348544208380335,1043088755346280022035423094667160388203788390235192139872361747924015139667793979440779370931,70000501422462778904744109116748757485166665306703115578002651384393712970747153201736934654395458047]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 691707994082655562274907947655136449155198119599172426175378567100177376387784499447753429754853093443941340820512261321865120433047920598845592516926044156863493382114826531850616594865412286289836994607178476113589807617777011511959704824962641787025262147041152352518973382221403345077511222129799853211222417642112457503063686302757159138444671755921085709314114294866074729786301030423485992502640354801062426848415147916454026826779578760928077446417916843558344058371118326613132298918619582457663041100032868198370787343090374209574851881476569817102038620657389472633399547237879535124826432446045559694825786389165257247856623994208862705855030853389682004745590272688674505408439824097495183575598622470637727603740243222051950786702872839230989035326138751593306999221481775823958160797914663801401676496485606515198563838154174733371171469602823833901649685501433917003022346351693491669445424554319141302821334110325201714331771020630157658182815491744579091824895087332870100398607371632213063109951438661701679594549226416910150714918893559211971239355533597773494239906408359168323329296173027481659394337977365767263542113221358304914887392917488295047747372148387380313808181855366512671416763984939956765937795641459230917710635738403516570157003322854696235876234262340257865395225037373356494973291142081893817645526782867523721721320815339557169736947536905860540127541389688784441142154869771656816243416136742322240201472213773842299794063949875917843918813778865036616108041597669542048756767346827333114581493930002914725829936603402713785445885110045518646134130628264482288117234046812956808495719784836642423321825646649282621176369871620153279908251391559571518308495773408914474940080076598555038052952755392523615773648105160760227563987125344322585239694573099831534976747395819907007702007907213667710922955681952265699742888901837654271370434839699818541415632648234958893588531300178807464755821118908806094378497547725530666146871236037371428719660914874914984560509345537168732628710740713114323876596327524936698103840573974694059231465256244459650588367526020667413483225229871425621164648634960801421718523542307906948101976535064587256129971421555471099565327122008902716952374461998718269519685895801147340020535284628026134449132737509617773179482749351089377891781733126159537084381087178919770617201704721077190719186920689723842585945965232491761370553934440432721986305905303415339033975534764260635854383510439214134422760727989339715700085671132537792083875096826800419948134570335997585331848481936572058403366417997811607312113542407056942128763809234907584302126136666192710830180996515455880594210883936475905857081524460754052167694654178716905596547266116628779465471854202202638630521872449662095648914891366895032747193230557448890957608243150862672042834360073534167054411754459813036283743326576805365164912271957981)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4090256657201417730233872261674,2535607094258269659375781159468,6277862089296600554284063486939888062580696521337006891607,81087938364829725631864089626882384472,309522350427393520863945305,2638514562193012605002426082299427676593106265002098879847819005790270477673570914,231612119345788443848151474644302691104349027684562322549374682914211908461156,188758245818256039705050897848358969957,70510684550937415233423209538836258510672930663985851066884710,28272963787327690899432553056942821165147610934280319302599664478052590184,6277862089294994873403191189597184243691223871941214904937,2535592586705766480248910160490,2535609513438290645730796741227,208709404108663928418359182877047792239,2535592584787070889605378646641,30992789678531565426005931521188466,5567650274705271955496625107398682405274106149703629884989800908071539,24339891873029890508270741239014005,64474454409112588224182001187087491702,51428270755444944093279454239770597276118659618593289211912827,51428221646741044442736131763970694920073975295922217086788220,51428221646741044442736131763970694920071909260585961617007229,51428221646741044442736131763970694928537784198797928397447806,51428221646741044442736131763970694920072499556396320322658943,51428221646741044442736131763970694920073385000111858381136512,421299991730102636074894391410447932785252050253292875520771105410,34683752310534458974852,34093276356190658503301,34093528557769791251079,32322316867520503620232,309522645737445873887748745,37783489987423336538762,6277859089929151718092196623487160976866112673599030993547,6277865082452355221386813925079926666039190042598060761740,379611415068972046080713357,309522350535453520957973134,461828406966557793710744207,51428221688637545969441237134418305704215819229982653171540624,51428221643740215670635899486470851765757316183510511668077201,2812710998254018736017188758162,10304464406750457861770589613892244,9817854989305323973027599137677973,421287938664837900079190568821013770607821992389008256651507704470,5567650280530544989530920112211325158937437890859270428222519636566679,67130557571836499440585700758889472664,3774813821339754409153461302751575290985121672081896364959759552094874,45610191050385587859449310815118172212479530244664587731732773895612834459,631601295689509834648487966415843242844828,45610191050385989741097906783574977516897743866473199369952444792440529565,3050430545678850488929169842847,3451289524820274782967665541604411877791565958234858028678134550143840,3070244840157428127490381030243,1897366484441572728478388002114511509108873017555082700966172664422458314013975397,28272963848216582632991224796797627173022391971728034087625341690472473448,3451289524820274768001157533862792557072395562362704630050265148859242,28272963848217586846669243396448732230662343026329875774997326161306362761,421299991852639418696751540760200283852335515758323329073359004623,128285918066809520946887028202214564818,3451289531047282307107677483691872829856889605146031752971581323125715,154185746513251787353819474159477715333986092867151828980310810481744926476788615072228322,28272977366032302397460966502405472026166141108427843494003255188080993277,18821502259918431073464291279233107574984311048832402905143083170312823008397244605439]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3878027371399649951287873179500881937012950621534054488184003378886297005393969056579891425460502281223921671337318428593347438713058297475876976146607921162280266929636535528986971765543964304995180975965667952688655134155489524164047754269550986323317607171534434064314312250330181868878580468689290617477404588533364817690795940206853157101650659896380849684504656275311150837086177760255999524829219783728566979382540398743444301212442348868755287493795457177443489764595825299788689750681390296956106378010672717809895040378027896130810963773483735764611512439811908394741631130124388017366304650538168867129892810433265919317002202528079927823466081239398125145732212217128733603327263044010342781997444271015107090422591169707948864207316118035061937731420251623932877870089278329765828677751185919555491782118004198987914713997638693202947564180837732729898880853972084163254757918549878814183206698295256357108362572569803020024044081507517252669869836100692207131206070843630619695937890311633340921103946907968914965384089985472807803745808047094444394322229235461178943715903319197465140060726454351702387231983590477435118353727916274818506021819321400687079685973961085629326579567304920913736811766832069563369319081488982899819218001028498647367440185933565077548805518923465700846779147896314954712337885731871115094461247019453434436925264741497093486478959715936874407495234551050747736104513285804371631787343477279944795522012932134686432269994529654391809409517381850769683745930190513715845786680627799546876189449946830660333881929649354674563473821771512232269896622253091133423536924371537534034041942114366703785393297704842734280543430184892527907276051183855090155846496866631246506733634002500556714763660383121676869297161508381502743221333031690498711916733797189476249439822037447709056990367896808776057057555610782654208439538344578847192729007325218334597154866897941242091014849382211020842411305590549450129721013297747016976299460581079109463958411646847537609869939220161032006073585045542921739569826349405508371253256592514376237416020524208577961178316276733352613145290984975648774193612935065180311216632897017420725238038446785024698772958648705835215283231949885101719242519066703145110153114479703759129324656255402725188581173431491199939763511628836473037080855482594426945161861070885520755522530763792159772428116690396760395980048796950201195028732136326278679098707542808774728603556573020565720834354542761420952035451493894478416892552617856714700078948857836380776044473426221543065325600968863867167973955681219408098927476269180081756517281258412127708904865406578024496336592826355892198745104049740168797264845915889461049199009173967110710843894965261700562560433075631739728307458992181702178913840520161589967609815923167967819496541940940232624716644367409011708263618968881737982742296716743615087221427674379044586859022783101755948058756211313180890013658626735334330960164431597212792202307156368818024786782498244861305783722455141020553752371190908354668277458841825169824415434942944978201263279064170437283093611293451141486967643938670341990966723381036861)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [309522350373323933029901410,10304662521891426229021343541240933,73112570400034631041100810131044082790,3451292827882797984077560311323679068475335864552176817822145271211111,1257849847316485728441354593386,4326845520656268923980413987242305988397311089,2080014540567569833150925644613477519565938,28272963866321954068055842039431847137308502693175766111370940360995284084,2535609513880958460305370588277,3451292827882724424291598748658477867412315132996129728569941081629898,309522350427382513131169044,3451292827882332012643494208570988404045246150268295899072169162220828,51428221535984795808809362856489279306217533920093107977102623,70524992486200782791893515200403143206188139226400,154185746513251787353819474159477568187472117050088869620546985984057813499078813303252259,28272963787327690899432553056808967686647827889736696158925879048071685413,499301269460948690666628390,208891302518328317990911521455627860598520466805297498799719538278795014805636253560743210,2535592586705838485071222580524,309522645683327904588473645,28272990846015278483796777679805698076920515229910934529158747212207269174,1393966072005891289404197322801251133302074,28272990846016283237006015576415982067982436290995889586688479595964310843,28272963787327690899432553056808967660061077186571286665613488349797459287,8609089558895063931674404811368788865408476504,373638685084762027959074052371046215818426317754148449238650427739672747255143,16514582950400377801747430264880172883747100203377933083322702352606206560819910813036,20284737160649179937807856760137070,231612119345788443848151474641379063289019005098959360688046773348173716006255,30505942512520507678364206554195313,20771604168764290551527236701267316,169106900629500915142899441665660671686765498973071257917612900862623348380470167789413752,309521760131561158234908025,231612230582615614297965294752253929533994693893987040904680398827285810423168,231612230582615614297965294752253929561223264935922247271647101648264876172673,33059375942923203683718,33059375960545186325897,19311171596153290128352622249682316,309521759915348798266418573,51428221646741044442736131763970803874514796229949894568617360,17243083784985026203342228479938992473738002795253050693398903871834741090880171091347,2535607095143641321729660593559,2535599838342042629388156315034,51428221703623053543064206066187768485040710425713703124379037,6277862089294994873403191189597184243691223871941214905762,6277859074216894019622737611484874355133665235982944576931,81091264709727376477944521111415104934,51426750325297594956847155329293887818135597272479028181345707,187009080116297705736074702537167743652066271403964252781628732415261291663572616903533996,28272963787327690899432553056808967678669782250671446003710064915235612078,73724560639455395784507133723518583715717336651551436737488303,20528036918819186818103564265334196,20771713024061091267226200766686647,51428221679674157765768192544145520069021196539462778724197820,28272963787327690899432553056808967680663624244348819813065775506461435325,2535592586705766442863904204222,12668358732483435236403707635035471379588883906,18243555921151832491818468031184999572666754499,229721881895267356502107588,23041778044314926414897535674623429,3451289524820274767997137824317500939041867246501380894116846956160454,309521759915375186545485255,309521759789221615857083848,272037975254912675455837642,51428221658715127535794180961058578841245049191177841941063115,1897366481680698932004056880262177286463643677142278876818630845364773545369052621,27452034149688306279889,421299991828203309355433479193199959976313093614960612127140128210,309522350283216752083871187,51428221595849730018549648744190796682768308202952141587621337,3451289534462932999276665802481744396173931659893483280290641614382554,3451289532253270564832042254879326027838473889752929851853620041393627,51428221709598768541106896961238069977095158803518789357315549,231612120114234146451859457599165937594356756401607694887106874669981756728802,2971342618559463272348665390563,51428221667698613349478774032384526549743973476402067467052516,9456343595365762062888801758948661618039727589,1897366485104032529755487987650885665056359103038076266756147223289386949206091244,1897368297558605613428841227962326467156769438231330722975512460499557377676944882,38483164149687389217731092967383258636856866187481223944368924082078445370189560313900504158297212560235163297279]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2742476237562437200716694721731942034159247588015446522714761168357922835181007979518313630510624496820540051481520169743315916588428301833329097556927142869831296752344657685443081729005026197633551811186596592131901041717218978104515691409691052753633217898550380879375353708274852637372594685186754315746874000094931320328207307923318074221018582790435465891249726664047067519554959995289117741727576046972617192102829259045002025140273666633114054578286136890419909292433658277265259238834507297159914673336547269907230513140501351197500111254196985970459185409646279905854068102305528493143464518509169671865455232883677100817059158659764662385029083572313885273739353751222436150627721714597658770584261937667455435601891605081590318090077483669686116592447995864889074246462079841356236554714964653371492550096985533862976264563022373946405321082597046959404004951143198583023966100807435731211067210907609436871504574930515143957293278062278604547357049149894359023287087798875411272324178881943791910772639776880302082920925049297798575806721794274034339406701344229956341305273170481524459106106873807449541683037176032279175492925808355485058371070658545056396583670116664051818501638856876108287163969548002518092501894839374022850861448157065553517154093723624352036901287726551477898132286686055214786193818330770449792436446857912110729532950993434892514948809410824677634939076970211021016937967917510138700194729223182481538978622737106810261384088111341447740179143507646548733406815884020888928930706602926770680046726262059378900671920372092462405193633410703325815326890904781857064393145012525595558890931910237200375358106384203342275138299426365942024289395131870233542736873555449114731235755519150391581829285158993718575805620465409081727994306642166920399295600636033397462529948628137984587728032866252310172113450397282733913181316659822519455020371256029944344691858877526632607333849908045533808704874478812130377484836435162793596283604284642646017478579456017877864358848896126444244106379818552078656086275793430753435307597669581029879847283096993054739543875461686521919444113952355641726857134275155095709627354762768313834106027537495989045483342785369330853174619116138604732169670347410202770494838859269902624178617965282972550214695156207193917676330146400921369030146757937318683396165092539287260704208593785233130537186575892805633567699466029070032225693363540499181641776887198692258332351723036579975676512649998010626897489548331451198684252100855690698937908444488976784624299976708551487816014662926169166765730845878229571497377150481678456082340114016490150288462244038696215269527828521495829803931880638429203979905964716401274438892305620053031757114485674552965841466470847106190089983332313210035999416504311400768290815166368105245928413393041692617561744919855687563868191510730616933648160397563380714694303783815646636451823787458646754142514906000461841813636695798664794145267182379603343259037921661559802676299345042947685957942250256493168216061674715085575618705358055442578547056139889870185119523865763094593684285)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5174301065441922004403806398920305781714232932,373638685489166164881887261505146363836572202130640626889744094634770546894551,309522645683385090199987938,51428221535984795808809362856245890398225645316955698463778606,51428221535984796031827711188858865045597023818773851699685332,51428221643751907906747446537118320519366756146423465854281688,46051902915311461864532688250936631319691948414411865687889586729840977885,204718312379353883916101288734026803166,421299991828215283073195729400068379446641687125396381883541399519,154185746513251787353819474159477568187472117050088869620790384805240242188295406890330080,3451289524820274767997137824317500938555029994891855105686717401901025,2535592584787124941598879164386,3451289533056837669668942073757752105990447897853566776801703883089891,421299991828215283072571308534509521998678687013762227761373947876,421300394028509199213696477356264927804392185657667556937495750643,421299991999726058967520029850956616159368775906674818805033347071]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 428387084115650735785704780788626895296203203992939448388537598505317123094746188462466682991472642355880511500169536475524301505782985174899674743072311697473899351832206406156663310602811258388140074361271759342526336107714125289981515812665755336808968170928604274062590641072561141404485515110544469371627704896494002979221664670255930052850714239776672304649041101496451635854527959998308014534082152661610577494600154111912417944783367688260819075051395987247524992745126219873121677691857718847855893477077927274547247071154836043579056666039762619848178525733837596533139966034685408656966846763450028730006219107585736791617367561567576924189607538105686091552681610443548502708274295778295321787310146857195979529449048170688962724600368491356305164070819999515267657181550482353247544397966566602912714010809708396404788049290038236740111495868416727858481153765149521971944659095568946366534683811893184495124547507095599196162670846173832599599919169706527279742154118269143871347262886970111742743081182186203559808031914463794643793195675171400153134024541021344778463138345757300301916506923999432380187042097456415473359490176899349181780867535947008679802833956453474485810279835794065955042366271744927747292917494580261322899953530310846091245530583831381798087398785460939777309763443504614814945604392340814118675528190387344099648482765086737817274900998540007223947740135822866797888050032708215353876494855402729676797714747859299640625035796906195287914790663877631267524132272903546652074611388362952937931994139471336213460326068056825157249423158786375652286306634066393575291861857592764981060793949672300527366406255117334630579639074897340825379145634945359292488919957862817694335145240697280740402397361896004447810685543805868295412554108666020428757242436279995127041983168300802201455866347446171093610948410402506421674807106309062165146432013395198608028742591309150799704780991723348279180664737865255526778323095356323481080684999773524830657279750897793980749352776499408367972402210844912977572063566497289306731672340341260484808458358786376256001594283364580525535406041128684204075499946821445801562435074268215569693241140345026317488179261677395167353771221682037958334320999620310897634634024833999829086934587635345120234847131121684041129026359154679578772754930293820957073053642533571459062080525756440015513834624501619914724788235953352651486011733374615673273547953431747562832077711820365778088581272467243316275639200737450448044385579834897212688922274569845223827545453152688595993648570238749322088103558312196562357322365812215580147440997297478910438487023920467694728419658383807161639157260375109732749967158077251594737476040995911279002399061591324835681719214797383038679732458761553191016884509599155582927962148638824078899000067371705630122686062900932570683623141119592044762768194266987625448240)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421299991828209296761864801156156559705603881118513717061677918295,421299991828209296762266214569730110922151524047421387568785565784,6277859074216894019630049176758113016531071594629591476366,25074467756769996520486309291821321028361238881739855011104216100061340661155573508251,3109815400085126236027799709854,28272963787327690899432553056808967692630976671542473114841768763608967329,3451289524820274773988199303437384089087718375271149084931212786968740,2535609513881012503499825981606,231612120033346078124078365239293669694126886697945574036699106434642425063592,2436527157022848325456063473834,2773112635984218767575747274924,51428221592856574665295952255900641357366597937514840473905326,3783299521304600310704133351599,2535607094258197599580035000496,421299991999854780726859796441617981356125150202312047195156031671,51428221679664656890061058494678366071287620646918868266559673,112546911563829005574923748960090385126138565273791,2535592586705766480247299549376,51428221679672696085724900052982331251902734075256230743812289,24989077542822864908524257444407490,5263476818994392836648084941240071403140950216,369436500339193083457870097208316427530152189077151720841637522192646834198606860079654345771714198791118582740199634,2535592584787124941607737534675,421299991999890704437417600468126856653294816494752267078146107605,231612119992906158123254325836331350438291995389561277747458544492040974411994,217630704895485827718129883,170161873905243075830731841512727292127,309522645683349901532932320,143573987278221692486536657732689766630,3451289524820274767997137824317500934822620929507563470537977449982183,27451565562001939146985,4787213231199713579520076787788020,7870416797987228882221728076179705,208708268363061646603954440590077634902,6277859094680236279658351761407734056638774542345044404679,159522126593862747489066921352424761803,421299991975239061966022649424878009029865983903734085816329087456,1043088257840948041851574340051118705728450682406829813170518105171081405374537816435759852016,508579344454061693394539976957546929351324487414502631778940375218780543675291704806050969479293082411966217103157759]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1123848378950104992894244149815555852841317642646710417011365996439223157029093218427490749306550838966769696508146786567781654975480071030087217320920681461359690342804656128728185600257863155178602111111024671747780336584561526821413441352100079666236196155801206843117717599530144738586599591557897327730971059778408040514945855995183762996077222117941236858733204096654241374728164408321015828151148699651536781978731188357784383043362478556741569585811035889140440056896080606692184415759672989956800674938792833115804309735446277798506616924000092739510375916116234561518093052556143230315026909799256610236134341249846903162910682086107617319776877949719495588359413392009899242912740763867776204946876181894403510222834618737300853732906580520190794459737064881402432344877718112859087336307550114243870548493046599860076164303803691993057812029317721685623409842704200154153888879066628422970806176646036556691721949663442339060931246083381534672367092603475253510373603258692565364193663840029836406449030099445753196617626898559617296474119206777984118156172405720591302837967642273448466412087122637093249711286507647244316548397439692378690898627520712082584986790896692382478381473682537236423869385216180419966719903783678093055266578459039555516286118940291375340754946002283927904875004508013400561402996357302532707409333405656729033502839688600355064908912842344444730169364486502553055103579440051892825277791378225146529368035653501880799570349507608813973041127114584952183723145575956862996912887035534422356550602562764554446316298356496097268773596233389310749149135533888303721984792097774635804694725429182648421722500657324598103687828626894425462991589029425598092110136669146675950527581293155834038249188103444366609807174270376923753289413659366108844333487285967410039178007787137325401306454575373824829108099616337790782948605894910811090538495421193425629128381456970150476102776150718152966512405713367505377252993324990798536875338506989559381477053423238913692303815511269277250853931659063975900612166717753939704122230588933604938304685578266572975030162277643937528110308162322120507323783480031451868912184275675967143198274648069383167592622445355449205293277571093049793369390139572640497909036982023579375761294503676745311474257032788039356489519496910912694396562266057293043966298264920687722353587257598951561491739547198796067064095199812143781325348208849214378217686290039364554301808497577831730848264086502618144406368391758859009585442489948638579372266875540340336424201600404645438505932000177545604042942323223350046622630529975174432316143865638705682237143657836712936344935323684968073274049152058898965542419961521873507751284830472658205828494288065937410961028654444052852789276614732912454544482432359517063804225703320992086424713658986110642154087076641464801842748526178325189714780539424222568433447970785772387973075755691877216929430137145747295905834504459376760404509060023393416282199746556150941626240454888509)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [170161305839356538904511919130093038197,51428221676664924556399256509181753155169864529456654978034415,51428221676664924556399256509181782908044540185431701761993549,28272963858093226176071169489056028693736233451048275084908344364661910352,421299991730135566996054197682245945273921709474787574792798514001,51428221676676616792538024155178574737235626371268745297308607,51428221676664924556399256509181753163633674387095487291239406,127330231038771996693736422362382569876550882015511797338469756482211836507611856888572927]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 15315967400969847137675087080711917022014153865034752561511893388193128492226762422673947034338373818979709394522810211877967040062936069084700662682176933045093718867462428094779597539838424836893613809913168635351357466964225245433455069378540222231679111022663701212680460851716561783486048606584078882100899438030640952068266840941491511623302897280802686197747317096979574401633333311412926666289525529486960267930086336590377708092561200318056181597412918185830464071273846449880338261962554137535468475939280525439335572363129112457074876597469765947070636249896894037595625534004060413835428771276870740469373473366408649307928361018720894519055856391996960567621114108042264820388148360006968552811830829823882443768020811712726640728710777029888255036529953339715458625208245743318741201245222392875680546498791859454315910675923754496040828466139129616101052462015804091045039508052332023820035564297787970619185164010553018031042480038904835784919935642309713276941632043866278486272237123913513346711714482768224468109785351804184651326636687285179298251045345974426166081291080637562361362685795904114640783443914337323314233294656590570309027841989751277409789556947340922750130713947129718455704204358500596825077820025787626524528368108061788138990300834608317376644895601656899231671816950965671213915744192996707351552252318869029058586088056954251245212815154525610138695915211119766427898876307336255140353196232480328429534844453068593506806437518958448730655648101620637806332648771181431884049779702939276048816608534727275521285402540206515741034656627372571004194339926805203490900424264447425982459751131035564017461735657220866196602584262610125862956512280416816390703402545137638396762760017495262078537502166102670016672674172985261336074462597867665208943532304050128605054948238909297300566995892589130714987956047257535202025540166044844458108672823737895630720184353298455646059681763310988045257300936913011682950004424380040162400386788860818687358551060035134614025136904010694013593173392329836035345099291579401891390019746794229641942810783774493856195887292980995251513307627253503823201766515622462081989298640683034009475985064287306004938166268830644001794835543774726432513394648403244572916162216813584298875482290270648628966035115201220437437906469921557464567908650098681124084052744284873552202755186328839257549614497298204474867045856375772689627016944484206573018345278719959962711744766288022635120369595402147153297853524689053595279248257782482980830252359266110939108739384064737150848544251562257275474184104004787376510182186386491925479693619309264817974351522351733381502852019283817010947013252056868982363206858810426390440736161695648743021556522388209739436758057152680051517)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2693845784153945568554172951566,204710523230803700404811102360695516175,766340221116914220994699843364682095574883586486479888,28272963787327690899432553056808967688642886847769521008876938663241526290,1897366481680698932004056880277146352054692713887183609394522421085208651901611047,3451289524820274767997137824317500937743268095719450156976509249301544,3451289536471581019706703955643644435346304795786665324113148494916653,631625222361430574600788342190643834661934,6277862089294994873403191189597184243691313970322041383983,9655496677275328908412272786713651,71786750255154611412483564758382324789,6277859088833739113940372414883880939971644199768182664251,168827047380080497899683675775417363518,25475914766627096899858909533482052,691534861416281069104358243268405186964551,3451289533056739583966188894883587024725646806675586860622568469474377,168827047142374256038339982980547095629,5567650280530544983542416841037517672169115307304244938105274957999186,25152030183354346113871488442215509,25151990540258574163035410297302102,104451569338682315677182265735838340099923420600387856091857890426864785501801276336069154324714663008,523473735339212687660428385,154185746513251787353819474159477568187473213176316867797735638747682350711343554984324196,25151356591633120091309050243624071,6277859095409381444669509015643385901281285370144580086920,7870416793151525603732425051778188,148886355555913023918537287116444806288,64474698045615839901303112747602193554,33650680702579786296467,51428221535984795808809362856002461831422538503205614900751510,26566248156187234839703,3451289524820274773988199303437378771932267084945997355159159941016735,25069652535738706398146673425034401,51428270755433251857140683271028433572290534910829113751547049,18421450109367996951436727452038513029711047850,51428221667698612769659398870588324869815298387544668311563435,51428221631773441022428474238223547996816345481382190472670380,421299991926315945025090006347299741929648068109637665098068044973,421299991926327926415512845089423175737906676197832804433055362222,421299991877276087717381562879832637060838174233838013188192775343,421299991926327926416181894671956294393475482905187831375314988208,51428221706609633030979714120761924102125165682315061515168945,6277859074216894019630049825983407776260087011392049556658,51428270755450059349010109076752120867125414880652343169690803,51428270755450061222299932330524435982381223241733005945253044,6277859090295508360213657700565264201307198999762186972341,6277859090295240751271275333087565772687927219424115207351,766340219020616945755621316641109733053403707037101240,51428221673685653691740331333074793163924839775386223557127353,6277859074216894019630049825983407776260087011392049556666,51428221673687115193377662235992996848757556058405879489670331,51428221631773440844022512649978562864530599300195298424827069,51428221631773440487183362896288561936864088812481357186247870,51428221673687847728283170147101921240286849470402924207582399,51428221673687846657847400617632010446572372383281571920522432,6277859074216894019630049825923970936715420289531179871425,51428221535984795808809368174456076503126174734445153214704834,3451292827882577307712831065790189955464578170687536337745618201390275,421299991705519846773626270252148656790985840098638318083920800964,421299991607440132158209383317213635568798092838612455756507032773,3451289531851143663063603396997910992404287003176913742276330479168710,3451289531248860736356003831068323867514695640119716715219952147541191,421299991901754106715436052853786858938306944147845332996841221320,421300394028667838274563616604907729547744128398558506585922383049,421299991901679276004638460979952222395922498079439724748662549706,421300394028622952637660588787887827320178631334815369203597880523,421299991852684317854195072494555510679967489586292305646853729484,51428270755448963222782110899563468103500877668387601220283597,51428221631767594346829568093432008348318914044512564420193486,3451289531248811675549531876163814393529370793437322625436704415591632,187009080116336608727425939178463248274337853165586177819391120317359110698250027469810897,6277859095045121072596709817249541479015847033305895972050,51428221643749716546348481377933613623081419048326513791773908,51428221631767594346829568093432008351947314816834938384854229,51428221631767594257621142781438780770389027732522584069549270,6277859095045121072596709817249541479015847033305895972055,51428221631767594257593918862451461716323051451642037306567896,6277865082451953807973239968195379909448307808747541408985,6277859085909130158397695173579657608985913758988155399386,51428221535985526827247867037379252790005320853329199488216283,421299991607440132158298597194355795209047023600819159111883467996,51428221535985526827247867037379242886485006570287000295222493,3451289531248787164597420855388365960932776561479392210750202839477470,421300394028667853620553832368915135419045653747727877067964329183,3451289535065681897422716020661170408550686137345129966808393695276256,231612230582600803350093962486365600689232342357493180366263646218334774930657,28272963881131093521134996451428538210966888557792243347915395743792671970,6277859090294750134876907659378451986885928955470983638243,28272963861382828337123605933355888857363707398856273273537379142422932708,51428221670691767587667976705134554687625848292663244935834853,3451289533859423890549413514116560330368627891787274906735985724665063,6277859087371836063195895945463648464326453509605142473960,51428221631774902791674747523509229380077681036182184476978409,421300394028604990050627307348670852557156019034725954870094245098,6277859080793874427742858192224454253310036411560525999339,421299991926315951236471965003637144225968247294890734575718673644,421299991607526945355957498909707503358723866730596669093133593837,28272963858093226077991455239014551091527753333680382341459163999118994670,28272977366038730272255605396139776523459990643111459995758020307188100335,6277859088833070091584416496189634868423464748923003251953,421299991607517956024538645738160710881888507696891840569969913074,28272990846017086485366757811132182695576819020900223146823621800896146675,28272963871255856392218578770408684843210981980474337604382468396069334260,28272963858093226077979474944494900227159425012435454509873859925779066101,9817528113892864852785368918699259,3451289531047282307107677483691868841604648117171209556591600580144380,6277859081524625246404986418968603106114535968816871419133,6277859092852154992754002460003485086956697756253805784319,421299992220591011121199687901432630630410285957583693895672704257,3451289532655103158604194326439073417460141461515281592224476321721602,3451289531248664517063665932220670469959166518176043952102041646968067,51428221535985526827247867037866119757013116082820729395391748,12489854733686632744863739597915809468383669511,421300394028509199213696477352276432520615813943277320678948089109,421299992220546113790900882563785413432349241743219863647952481559,421299991926315943928963778349122553276884443572425400356118637849,18824146190955681938067248637062430,51428270755433251857140683271028433573499460730443742926253462,421300394028530153128403155328101589975171939951032673360323980761,3451292827882601794722257111403464181480157972505719238071447855738332,51428270755433251857167907190015752627565437011324289689234916,51428270755433251857140683270541556704176735100499918832709115,10520321588761395508710637628313338729783705869900778221055]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 20740490432344751192410930718826548659911447248944333122687987715858892097309241973892213303316633590144790082737521794957372793228409965528803621475168029690889824498619034544260163098325458272902813192127218044264750230310920611645360909633008336858860451677334756872765408542163584186155995250890547743699302516923300203873452607147592263709923649129235600737261079658578558902183956522768083536132213647386390618953483980887033463827473834837748930038444291868820675547377835096999072912465399975849491512879952244848369344659325333280834506513915521525428058602347208020433059300864018568482898019364499062018194920202653717611558408660969698560845399402187652974740998593598988112914215736554624342887660997811924056169088751820576719681444808213513820063075275320755903363647467492597285727318287695977547024638063877789587449353226426309411662865124836046522653159955687804234527902542261148738142152904523842921521766748623403725791494622388124828523864597557513897506519569220883897911860181983020749940409743107163359313774953633263899578198413196424798651783155775525188668411698151056251725148927354229976948685112216505099879838161462384665248303291282775480259479377561739427112005459195209669222707184465694305531225286337839478890924445275892057341367531269676003464351426346992501353053745463829290221922953564289968400502367221143862068810326939694760579794631020830533694691809507194292900667047828310351854261009675904168553506243674158957088411066927115506355387036482754994211181328410052915713223990695998388011125314039787885728691394242474294464815696395474856657246455965558128704704829754782261434869061177919890992479354803570898347707311800480367788461037852902601297865411570337226817151849718252029092719347396964171870048767876065434955504234793713485874554994365791324040788674359023589129745353448738876969453523833363582987830489878037638378038949410049597078985300404850712529609837446297188520753455593673798519416454232099972608001884580145942523180016674329036277257080920120898595961395559001677844550681403693619246180257140694272375661115023747907374579336783702048439139576757762474284715802145186603098324511929374520117983698168079528696073842980094708396911434683202665893584859822324261962094924098622471990888558264390727132686509387134790625390104728368907680747744978446491220564868991512789520573410860038619206570640781780997340611640375753795380913444824218889019111726213052641627431180539801185352854678218924547398389421056852941577768537922884045494864509224509234944054510828245166464702214554519348084628905490944787159212092760334468166409857669267448985423251418438905837626550648893373443991523116331308140405911830880712016234198998143204214099617441085720008483144925428127425119103231217442551974462909025563578615764403556944148063161956621831858627370270499256962573056289140345736575166878492684059913236058420155595128887804288482851642933766860585018009072919985027407343515201350378938962150270343118351868290894142837524475702347104730438658783605553123188590327359619718025060020058077770435366070655112468655986404406041140544302641571669061493099012641051702161896552782306490505726829161106039085160785746423130307136887559487569981239146962232302211342733509482775425739557811402874406162565860705266558658594257198551951232719689215850410454619289060061108176449492119862623748235620088)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428221706615113885127156992011419335605034470122386322009635,421299991779187397289659008204626279323477897800236297322549915236,10385792160302343435849979581476453,9991724854884362403586470919998469620556770920,305894244352561382026784409,6277865082450348127092368563298529871115324108935932587695,85080896392741996492780444898810441394,421299991926294995129869686519418751140073136691742643072968076979,28272963871256659812188876509547950936455475352205215260358832679193849525,18821502259918431073464291279233119547605723971028317018698339662047947822457608777399,3109858921414632362676747087544,28272963839989662325552148438105060725690120052883772830236632235919191737,3451289533458645773448744417577829314335308370714284300787894709563071,51428221643752640084841027948504976389604090157926501800390340,3451289524820274782968396381626056794064034942256307169142416520687301,766340219912673980274046193721753308851872065163538209,51428246235504598002918949536989092585042814924628999108210466,421299991705519846773626270252147845385620652119264201367937527588,1450538720593759638809751811089081132862053944678352618462771861863575939849479906614212964140,761595243722216133912589324331523168880957599011869347753114979073106035953449832573670461427962264235913,51428246235504598002918949536989092552401079763024928191197176,127330170330346493143891846549588541284503103403116231355010218316463586299811820791967743]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2125894637417351997656457153716899107697758663066016528201620101211121673808991681379769077283439754929895416114714874653755896544381061785459288580889406529591229123842052592674474179070479397408104371214475276414537012500511039524862798712992112658935683561519120122597296373424016778287720829010766388244328055273682468706781417636170270295852892950113434067363800071291838852056860131345858683393583163672300413466980965392971709713091686880523810141272730387669189703885129143130726826607704238118271950564029978167219485073692040206971220171157722498861844199102021252804026153377338051580825148892968097595311543512511731421286156543743450098804152433073895904517452587377130815718628967743911479599440693591799817737080109110007650823823911265882037211175752856412236273266425233911303574725724000364746621058232663839519224950974611270045716373074433957703474817983010291385122231798826477107678152742129767269573971165277759239429120717227169774377767239374469899968673062396661046279509289198695100462080904801356794168998974175784122591053886753800464828963805752840454151955790737063451410897358187372237716888920508654179383946807383629549233202704189498675876703614647856894419107806752927459068141997755366357723678607183737188100209559785101207908408906181103522860388104122819276538460194829407336631882631342331855829654877672049706551591188766606992209649409043984611995512337212294881740059654632572521559089431906042732949001828130362991085875602373032491417782031657727260164705418364320300411770699512984971764514094048113655313224522575229696601323650871571685440669836163231032777438486660282704249516950906261736929052683634224877525173702463597978953882839485652059586748576234742741670087088939993545538375821768905774767887843707715708339774782921903075041087769729273878731082181308311541327612055909988626008711982829211515404243768543633584460429068051942421529777186030052196993664319406180034224948834914768815122298545781618922774790399632373378132358467804421044573246788212468064255808519915377360012044663368042741969728480981098591734645667318334567939560364764543099959163986076605414921315281739718181730936085895101702075194793470235907018442119466625474414906757837580170686963597929489933389233157573201783833358334827648152448752668961653573606776666079761936450795237902227454646678247147405824911128046897852651844413566642228386549953809828765265139342902221118580537564942436316496713831547841530191224666752241201693033383250159708908149711365859575621142062347099808205467598522943689846895158577072558033651134605907459542513573004568212763756501046147378567279074483718217971913447933147745194254936311069720768916019607433717485957884565560921763969178373800108795625658284367382364967978754274003864561369464380335453319743725466714502886171613503320124778652286633250773)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6277862089294994873403192082151988836963022432008268066878,231612119345788443848151474644302468053334916993994198282152583036165140820049,3451289524820274767997137824317500939041342311563706431415815969583189,28272963839989461654456045295154391850962097787275206824333424770659299414,18256288239655006581368133509492824,2282725275165322632633279407965897418845407374134008513517206878635923716149162083,10080231914006174634985013258648708649549291897610245307217832962956533483841360290029539105583207,9735178015799146645237975045141350521872021225371521855593,430395450176852902573912175,28272963839984841217147299988871072622903121896382655237880572249979236472,51428221535984795808809366844741203852519518910041366973558905,33507808469375222360948313726890108,24988770498633535441572496197595262,3451289531248639976181097460556614795826012449904785034204166606991512,421299991607529928645951660494867203474545853277763476858292580506,84415795012872878640482996815865196701,2786652447526554082492063053930574646140352343812740511636710145873678819913019553,51428221664707285185482181263979858599881977022998348618444969,37222684198515558790568457725490540714,1897366486429693608189181447872626961755640617220950465434644409458155822247227734,51428221535984795808787584784519531702299844925827410791149919,6277859085909130158397695173579657604263385016788479029605,8296868221125181911010103388251697746855735669,30993740453963455133054126676390262,81852210022097077332720833220157385393556018311546,3451292827881547359960063133370061228807568892205529026117849274823039,1219695636015410572000163440503516098474382,1219692975612287873178114798410320614797716,3451289531047282307107677483691870171157479379283425433077883484942828,103691467597048515702517241013483352557,421299991313200988312137139370346801582131605817807811070097797619,421299991313200988311958722515735131139613741624837677794915955190,70000467803197151111328081182288338382539366692217836532919677426535738917397211875564309902376088063]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 818825049134507382831067493488715552728715467322244156793935417178781839857861659564577979010716286392117512550121780081323366560205592656277336503127835384348998445462299517232509428180324617152858254466599068889070716015652550487233677076876995142937051008042654010100364665043504025152949906797167937427664978452322843007296066172554243907090480159895059560996795575541607834978143876816679926580335493832042958788365259334616142521283377906003537251487763288322392687388076449791934570033144000513367670690338796691991417862576679033172039048234518093703072614477840685886240564474983689366352846565298292878421450553577145252989786651075114000795619835314354949881551590623844390038401642602505939988391517901430131969327531874677102317443662232452354895759336326319760771514374330485303474787960038017351057646838299079479325252957636327912547680587644898809754487692036786410149069421398562162245356168687171700276782039819731272626398423536017243344220234205616654127242315080756684538289154809362659077730415032580413095345243222511587980628590588044370631581433523893924921179274379116664346320427833870212937852633737000572547247059825891156572766886051546786610058315099633875755961716074506347576149834707715664469756621285677408632164177383415988486564686330943388634788615542852107712005317164663541660871723271705408396148572270024822267845840261068073977751495643786368170860056029465665828819708296765983531153226190882954548686531498077312933252993907632981488970882001687330449415361874216981665987893969439207619692055349825354367106161236303664582433112998152453953617178614426945195925042763718546102323100088272752160190706559197774848407999908087360139734291633815268694587176177705316342191649003998176770827936676692720767284540787108293826274583254223239098066160861992597370720450936737764134577161363487718351956599227571742065611884031226548612361197956258029141859235750828223530979159580776270637282465085305193679260887735812892438628983456057282859671939268853235967660280889010464179646168350433684189386903031896416504571294559933377799650945217801024849447599009401283355957422893044584702184026618984841765748362826919143882645403215758015351978954653896534826525197663648447262724730685057518362062334239347236131581982242229517302615669458341077504426516960738705046151477176671923542891523486672237112955277709664361025888767598992244269854769597259069063828598933707504484078850575792263579775325392324591688415172079284160780052840432379941288851367864525173127675775332267541639006848375210219367624094721137738382771361896013316287530369269030044535233301964251692953462929535888272938734998762967127735919863260401461368170337809739779459892461175801903165477406719245467222804880461075298383410116655639844607720507174694962213111763248526518943617769726898850593499618317354595157662317262654898072590825469095834501084819666779279542051778037079990018220078508250589018368780160112)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8544978989829233049959228049125430593457433477066278081226455279495925961819591058453163749716489,70000467929505815392909725225600682496395573879333144325153873705449704594273766103577679716954976796,279820667696832383607600020340551234084,8296868196532029475842405599631920619976438315,114735996949138726159863709352981088812039276212781,28272963871257262634640814538050929857431855302121924696231023851943146030,28272963838339336659826093946403800442121989945451406541092316919691620923,10304662521891868914903098552103502,3451289531850751329238634212363063245825553143242158363721595587310264,1219652428235001984631138418733408810906341,1219692975449741366444604713799916985299686,9991746632957792514431095884694734409816650473,421300394028509199213696477352276351390977399335820990360872498039,766340219020616945755621237397226017883475965516362659,2104868626096804956462674374992552792204324264276601821994266548768072226019292068,2080038451824710703395553803012014609478568,421299990822787447265766300518366333904579998894572793156150408113,6277859074216894046853968650983751801879110100873897227231,1043088254380183683505797543785605924525507403846901025308690891895741698376896566931944420350,1279385923247234530692636697821715464968148153296716096717128602772087750551005602604315194367]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 964722073387187121983261411762526226227677395184330452222453551107346376073369729296523756705567509192040468125412365829738817807328912808697884962921722009133626874441554346871073960557500724619951389283944819122688625910928072405132335424128638947357912243231635946773611150019149903562087718519714109158900349042438346368605423003998969576972975609238291684014507913019020132793221930432528950513484480916602212623746651155805729642783907978860925478255396650225264322766791245514219150375353901731826356269050933946211460834301622461083558169437210724930004273255068056610372496016466546990053343936532167285319528551292565428710229884124480706268696839645503806895250548600293612608706205806288766473083457858174722120790674707670456057329113244644307592690023028591434650578907534727980262181800224111593357332760758623462290747328236885747981652201404392809158404223107795918749734388435210776737167569112381935272046900627145113217341709516175793574015134165048140540372152307410431838962237643037863321467919675457693495220413016891475136899365196994964952600698946620068712532863365199128881459624348465022305851570485072266574394632258393426094758916566618049370782423581827666068747809246876189998775920801103782505267374316354074850339595503935381925903002693660085072052859182002645935518967197852743546479070169209203803012201748605635768509764715005251722497959534291765053809379065365635853056336670420939796549766847052827220768159752415224475150792162423241212272414465601809311184586111216919448640023071052202435000074182541593291022570072045038590880878144113947643633329462894719954936214944601440266236176430858131271315927346694877398021451682501432767519046661874424159596755477412948310170332204780644808662085923592135750089856199951919609440485600246801422564206809417412166881179923719785503694982263125580037232951123202222698072461179713761898294991926629413871009745721782705122536708287324211509881257986312448536627675455393383418099146515257792171742335227764350381581934155916821168337821133901463726606486719190005420848529464310504593845300612636807932830247188531178719773913604268714949202030644893419942831635614304207113097003187357659652402007942268855371822253978045583450690814368891594884455041739795359525436409677907447713817152821045526240161497003449615247653660755979904441060952782325845275579498534610258916525526689267153227142889386480780103857553743064022268130395357327592497025323726418065690134246295100510491819143098578736086461458087524553663098308168483327323896002187098340997202999916112290700031981754465826795049351876488005039300779717727540829475242637404039607801576683788028790519069324652746679967154729640443015645794871620354411967829759800003703445109711683392849048103456468189778965889457005557832892527697023474546379077595827007693600939764001342285364487817510257042975395180213410202792)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [12750215708907312237978790391360650438508317842578265733371277685899677329562935027604134472430604,231612119345788443848151474641379063256357878345825184213445489573725437310119,28272963787327690899465482517270175804181048122926364359921404391759590753,28272963838339336659826093946403805886637345572480208528545989566458017178,6277859087371836063195895945463648464326453509605142476191,421299990822787447265766300518366334063036323922957342160046175723,421299990822787447265766300518366333835244473557535236764351247869,421299991607520949179891899427337192028425910644516095919817930239]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 17139755579978346065585569513437125578073080762248283130261182799194481249019935350262227532790136836184741624411411840992106717799303977482758013379209364176158823938961586402310690530788208511070535698076660623476521030182476024847257542320748594865318989948991464567584613565006047092071740940876769108175998581496447876855847403879209681308134147784384504426626984268957563907685406419956652071023250955743451916751857512816737328884887812512468813718037705610613946108322666187980262696323265090884652999248995399667620040416865544113675896604831170694516627255678118175087793799838754673174282532736689706786311006266833127689190499669393884549216507461432977330464304232290519735623452535444211355495417591138489110745232497782954329886692736190304963084497675344915489439078172953176523673508786530780740048339970873893577654494455703091424669648440412825288682129647227619107187527380103016763475896919133526480785044691922854236836232023240265880467986465586090908803654317148720096292187447260422746999014436027826064528797864117812714040063327658370388472562980860158816173720786996567928050957912084161932583091516597200845392997167978571444851726586389832556592887889964028874009815219648245118531956450567088502630009160348878195117196130576625217112802894020143097319696230864968334544150578876377156188801085441408381545706590497438604382094044115452985217744700397406173006814669133175475181416552077018786061916227305052861308632225964688164045277513940682103425375270534809241977932744458344749175393427647855391364175658479755344359392920491693088229677328993605770283531180351689142954231744410269667653307088747629978648953849166900480174858534499123513250603586439730751059543697436302776268531452943974055247375496867342065960281973175862494784604086779146715453074850986673595360005098413283865972343639979928384510811298889789810310552074255691551053675954807893708596345695536810336323734555238177434951611795924367488628233935809871346944402167910678953573849490964612027339944085885932463706288949049398108232165489681387475476223846388005211324307237147578084866419196454558107123534143559452973333782198391749480091805809661332023352619054431812755595753813839895361538246901666356593909410430263303661175413037908044994846629483480856187366316090771209205135616939023095682035957754453270754053061882882008044735316396227434205726260962498995173168560678787912032745546626191889398754730257155325972876300835462927063864147241858057878650161052987855449814079406738574990707748630165214692436038768164199584418629996805499220870778755844721043651264803157640082678614844223721805232487845680765771655461391910416207239825920728081474139746153955883089114943296018634937831765623329962317144378332734042875191614054677904841898741795713995748)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6277859074216894019630049176787828413177199184144063969203,2505885650621572507310127462324,6277859087370631795728598091783346068922377480300641302494,421299991582920203504355161583480326632221722784018068577669527530,1043088256505251989996769001416178235272293703129810909970044459710953893285617335540934031359]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 393806441498794611778933481849975683314002341621617394180508237131285396921891591588840472097715259598034634381506243580758626637547575548412681234004344223145333043037781917218988298255606808163038654259739757955309548369544819380009021865555252424794451074391497438141855416540561090788939322833529378081172077877299808447254577745445321091431878256217716419744323509007829054974254555410860869443986430964157622310605479570543021948369158398524785118719516428290578657854366514449834095192924768326621527558265794209832804017453036082279320794040544053687119407109007852561955728060192587072863405114452569340969884172243925923702429112322451669859134359098382241634013102095982086488555898175945938567563246633648943290539823280262451699889365923723434814076298087698440690077261757543533775812717783945021993255185281424768512946792855585191035737156559155818484224944310437190688025060397995886860385061709626632519818967308491542406672450631099347507831758275461750597237542998094274498875471570367206867483591646913265937582279538934522609932958548356979504418882435377960272599042209164871483284127753693530074311612479547478131400645257619917087732203814935946445717809500562293829941735785067146312169152581414423725053011452424219839056653155039391253335342794359127238595694449274614499339440366096925694577350364655503964836894976206125514473865938563669647036831477902458302295065700128546722525102408636013570610424674958353248479055403038543174959677162318393383131314589905957373982514042991256603971267247040585611103114938594737531585728821655756601855049373615358742501066864467906592433249793279770145820052685342425263575377784426740667054877762953633617098056589915994868914463615766728340733072412033110940911035804800851520701325817731557898725531368742246774657303285837699545176070864523864664560180919140072398166171815105959904514487536858860574407649081169693352443369825195830466093877051900912773281870181647720340692933034002906232753294592174811015241854166264855218186800602969046212450795956273849462733565841518146320460570242316123281841456318158014705943983584994264787321515532742584234086217674505700075424088582354042905998537439574318754813235678647134163370987619149941440398905807285086759354620015907154653549461944728304742497224447704627423631456334623872868749558316565403486425023410095050247774944999016727387114587320773699027127832349374073619190294292961545852081453652002130453710539974204979133683638642757475349396724776964335817114299521726355327680847409726944582516951908293793471839450194672521269438485848495463068687646353168181406633448726696282079674527750849461243195192081833970036536838801416977220264309135894904191124209388089048297871498677252)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [766340219020616945755621237400857960592919821746092044,51428221535984795898023239997675126197595181939619795178010647,3828733726726213638289981908657303927174760414120211705043375293610013,6277859074216894019630049582535055692600227296984811616292,421299991583010009127642370724614459171621501567756160000471775271,6277859074216894019630049176758103348371303893900180502569,510157840991109857863849255955634658758891533027836908272607868974,231612119925499708030905938461014033417436598781854304862331712960000804960306,5149771113417355120984904236782332938747650689094507857969188642371635,28272963838339336659838067299058310148342976390619473192206453778808322101,766340219020616945755621237397226017883475964442130785,421299991852732219302269110148488664851219361727632275424549452130,51428221535984795987226220791797618766156496965252858256996707,6277859093947389174610685217193540150182997493154053536100,3451289531248345737037251299109682481029847173840073121048505494190437,3451289532655103158600906081586776654277952673277967846265056814086502,3451289532052280706662877578607855677898002756568531974073884064790887,2070078766931784644199443642728,6277859074216894019622737368066277569018867445253491046761,8763031037006178150937935151020394,421299992073426544059448188782576679929766880515156580003069999467,51428221709589633442217061369948590739234461285740102301432172,51428221697630896517769844744923906026306072197607957619718509,6277859095408890801048564141903609017657256666830453782894,51428221697625050511220521133251091286975207065529333889546607,51428221535985892202684423682582989727447140937419983150299504,51428221535985892202657199763595670673381164656539436387318129,421299991607529938145935343266158254954340058695245070325146630515,421299991607529936684433705935255336750655225978962050669214087540,51428221673671769203145567333187513236333113513795357362272629,3451289536271130608939351739201592595768971067846248295815221144369527,3451289536271130656829837391260619419467315666293410283900818712607096,421299990822796428924346197317323196377938012902081646523061811577,421299991779187399847286873533706386239363196369285734657418508666,51428221535984795808809362856002154811405232336792871008385403,51428221535984795808809362856002214243414681607316616577988988,51428221535984795808809362856002154811408774039597428666775933,51428221535984795808809362856002154811404051637068164447844734,51428221535984795808809362856002154811405232336797270665509247,51428221535984795808809362856002154811404051637068163910842752,51428221535984795808809362856002154811404641932878524227369345,51428221535984795808809362856002154811409364407465381410486658,51428221535984795808809362856002214243414681607325412671011203,51428221535984795808809362856002214243414682219894126830598532,516739859220394682032469132685864060778822476490479331713808775557,51428221535984795808809362856002154811410249743076933004867974,51428221535984795808809362856002154811403756345021409813641607,51428221535984795808809362856002154811403756381076591890381192,51428221535984795808809362856002154811410249743076933004474761,51428221535984795808809362856002154811403756345021409813903754,51428221535984795808809362856002154811409954595171752041232779,51428221535984795808809362856002154811404641932878523690236300,51428221535984795808809362856002154811403756345021409276967309,51428221535984795808809362856002154811403756345008214063430030,51428221535984795808809362856002154811403756345003816017049999,51428221535984795808809362856002154811408774003551034093058448,28272963787327690899465482517136213437318584768074689465608624886424156561,510157840991109857863849255955634658699459522988378682555796076946,3451289524820274768001157533830100190945529483467141769234299539470740,28272963787327690899465482517136213437318909435150929313516722710221830549,253323468170416505179960995189021934609792319342948281360203624320854557079958,3451289524820274768001157533830104843974176697151159599386871915657626,42186924961108746143569228987771009670225639081582865224990857727388858779,421299990822787447265766300516370139082053076744724168649802168733,3451289524820274768001157533830104179360178804696617366407302842595742,231612119345788443848421232780379592820569471148194305126734295512289116731807,4233132926733473235209987134962598385413246702375395427888679858551200,127330109177268516052953801731037888220631565374446500396191892855056704203677183091718561,516739859220394682032469132685864060719390466450876960018032146850,28272963787327690899465482517136213437318584768074690351052340424482634147,3451289524820274768001157533830100190945499766861274566042985676978596,258751222353415701840440885111304180290414350360987439244782301521653837380005,1897366481680698932006266738936869624564521978208414139538689679464975679925926310,3451289524820274768001157533830100190945499769279126205272244026390951,25074467756769996520486311501679977760670603284623624271786003233154299662849138932136,421299990822787447265766300516370139082053071136805866254560442793,280462239085412488482360444800433163012906461630056465255130657804406496213418,34677824935800612742840214609613605973305317292871996898731075972116167083,10080231914006174634985014473531354704166274255958409675893300285469711050448223438432603908225452,373638685893565364487265221799611713901702259767536595574532341117828570986926,1043088255594388800043851080215506664240409359993442148587213779235342524636180549127046216111,8544978995301002855579800442578208312548287827067034219379134973809778392855684338815634193824176,28272963787327690997551187462969087676768829375996907766011854211573922225,2786739291925143333537917902923322223463904289276674889986732787771228905152723382,22888965253016051315701916856503518990697895558012892579979163367838850682947333831095,28272963881133102169110527332227442148141869804053508718806909687262788024,421299991926294995130226525669172441141000803202230357014206659002,51428221631767594346829568093432008348320094636133281831500219,3451289531248713535967059023221815331382411188780758280888916251163072,31364986689341142124871531795720633756128784996131312781626954795666946497,31364986689341142124871531795720633756128784679210199062952444326366591429,3451289531248787146638488735866230902045897338267828379733529074252234,421299991607499997092419123603101823972949902733560195754807966155,421299991828197313909226668565682156987452784093286652233280567761,373638685893565364487265221799611713863580660512990266093629393518764277676498,421299991533880346927665156620194841992803253686764956389268175315,275662536672268805509134804,3451289524820274768001157533830104179360178804693223111450146710010325,3451289529239477013304816650350273261862971633833378641303658914822639,127330109570059708854596021031048393243441993313836248733291381568291888683523075471981044,6532556051762844809527936253914124717782571092498509199405022529359503885258747209577899472453268351293372925,53515433194147932379889967668427570289316911805101044903410478120237061898584023140770248042846407189772286343679]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 556566608419914818012325934823501172179058249310472831345436569235224798388074204034430039704631667409616923445110058920744857907186694083187289255627041891329967408978904940712934956473282621614897579511528100290101450775266083993099130564341303858248832617255469847255723562243528440111158924851203538341759057575576671701690033804967043192019135272976395943462561568685168017028260644712897072794554802370797054171780478508985330933622183180025464926879558859386355184022658004791146238591571219773175932891139674614683954994635369312614582939157188815408761107707256134068622238161001612589439683822057801735405313081620253117123106806679870469427632144256473062844538753159223481082676620485741555446641018193093474605255172767882154319409909337391568118058933384349311040110541611830815494855124604716054473738012239164071740656911227851561420046642838113903759220071983371264794793651283909308616428940876938095303503298353190856459617524705960148308125413221961629541762937751577031420832558416151219865159176169099613767427587610589558791691688784808147253973741935243199927502007844263658815179178683547518952622114489680445430092682302353703420323552475962811353578295496966188563034552327349736771077240836732019180547920709125789974833894502159996399152750551339191826021784769710171909245290284162965377952328203409451316915728912935432804492198101069124466091444583039153720244511377995327386560474807305411018823327963387542467408736579049561008877965055502051081203376257338097793586844128835817557487898823132662781017234733497112772090626825386043814898833495423820855846046606355548927614213051775191245463229603016556760085113532142419400110747509436263063225861083403625389206473796487158529839113383468027877953085051019182137040847013898123245012624901212484662696043063686011497761269227412206551431434721062954412558399567783182372841113371601090405738292152695061944902153621722767279357656765248258850202415524641650067006976676693938685554852207174716759374994221134303162239545934667555567583895805783555359672727263321357067584871987422336698650189930996672334614380731852107118641501790568330840945929324790483464118788725027983250166711509275218662735225851743149385194876538706425331790980370702283753261574930000792729276862719985614444521268439650380310277403220450086946463401203448226678369405538673139765607783075036538371462756581823283185519517394886445848867235079893863003389339147930392875135897080820746639058164448915184724417577277971938903699211292803882171012338774540132352426049973167340413148596393908708101856874695169366744488082963633075971412759848854954246800105255597405715968502131492003066685810686750968633216654816186363440139691218518335675393957318085818647036718134485189119206927384170930937070750071463004706294931329289408324483342920048997879016754093141794307715235475928437430544143515165520477807956264003169226864611427711787839866663350178274456858750921692389279712983477905757140338816463999802233986671003965508384047720536319202207027759796734287601476307393570759753720158579586646709372371193850536840507374332956144098208723982733688736298450969538765402202696332614434517189332300260886359168047703282438789399328092142735676302155661526333591022890384915694036025733628153258385526500669904802734888766477502589248447998792)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [127330109577491212380530123149279654180229256745181914535232528931617874338642044795665088,3451289531248149562640782108216162674352483503153732180595547512945442,766340219020616945755621237397226017883475964442098620,104453104579364383831303987158904532109914903498603123780030120302206960030773245548599336141277182923,231612119345788443848421232780379860478516506093122879456174919463724825230291,766340219020616945755621237397226017883478165613362132,6277859085543754749064969444028736396084314356433569627093,6277859081159249837072260689417681897935465271077492931542,6277859087005256386395872362232421228800597384885595192279,6277859074216894019630049176758113016531071594629591481304,6277859074216894041409450780248732754522406949105566137305,6277859074216894019630049582535055689353438080681094069210,6277859074216894019630049176758103345124514677596193569755,6277859093216638345052209764598081767844800218423308499932,6277859074216894019630049176758113016531071603427832675293,62275127074110090071270661127396808930528751590312122591787998,628634169118329482542102567966593376311969078258606916256004488160,51428221631767594257593918862451461712691846774220459490065390,1897366481680698932006266738936871451664597885189457338645907016561783635253443583]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 539299459394846470508530468546622221838876431961342271938720465700627666460634214215023849599774400114662464886504985009209754518071577023731221389845483538421292885692433647845917141844912631646590634570946606745449022734179864039507341470900641260204538596754719600967762292873802278360562206413746465707455310977488319863971423034369116432465906132815098520090999353349455318306695076082131425796590370848000408120972914689336710230354342497045783817572547916814364101878695326054426110770508259520559710030567715056910126634773450208646388630104178173564020121634008236038298240896543746151423191819765443832767865295586102611473760242337680139878349417628092863603362738877851317919348030666826214917157378596571861244389101080953395200206770034151178697900107233797726372204259421764661498375680762831812047453942237929057100938800324986461087879825027152544653158863931951205606649438075799839247473469250971426832403016679916008009459963155564802368005015672327564073244631791661754999420474640707049630676875444688125182400720120046905387706173246560796018681682705104278055009243621502167738155009392708551179227626163227730461990214905552617104457562554442789557314161913427427414361853060322025759272812297775292368314605185246354538707958090042278485897425949110654743599767066905787248424468651066713444521872808837811342660666148689707569994956341606285118685461886043375597671637144526406036209907211761940000892382604733995976692935097381927998320235846945637396745622972186027628341447054181314486297928368405768979902378759124380591505036255338805726234439013327716502753552512510140339917912309387847398395817762046250624934711818197504778888699411330838962454922745814639465727906345336915315315832346999834049451137292134914731743587825167843511543124480404999109662866252750024034205437616581809318842053171973401936320035756250829962754926846497142817837486274626108166830291712082873718866962033385205655246507031267435283889208350722252159349869952806034561614617312021464118245213075459748905790344135019113621354654260332740064557859225229107495372963063514861800164146110653231614691239514420942455250183609275089937132924160294236056370946823934844230705277828946361662541637116362950538514964058255414800059692929035127760572709835249975540447180464410812324563530645973303982979439732856522230198940623318987864309871095744862580165844870066913530316288335202121225424150088143292900978539049137204587511504124510941413463271481884843985322657184338045319580631698663822761489268565576610826147646111887603299053828092993891320668945068983290656513515304589360968540231281057918082767916641766432915017108143678000860369216611952421920526468297738785517401093384858781372055146719207671973740057982725322614596806224150013319237670368753261668060118742721109129400783069402934155691963170421028092783050086679521)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93547390017165154511184233080716066636166499581118]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 191 s22 15360 (Replay.Compact.unpack 191 15360 7625090178258766280386126249742215143873650403625814058733387896826855414325146389851054024685078084406304663114414684560398866698769738762717184069738512191566349258364097342050471945113011137418603312350626144331242719159104099066826482685421680914929681240874930770864899162720854517146748661872104115891338569597538376571630430876435754872867227251386325199277061711136933340892210845626179429690437676309883644094858561068296661846070405712122331196908193639353912855172209271810252126189166591838342432228420886967791553419436343731123448460537343618751375610615116350083033648742079637061844370437120888440561163924171436897087145339630454551568750487511207669477898468868652996035710093133617995240039339306820232282690639267380752906489267170238193970438991492448703339796309579694285080466383858630358343218567254129186062171386116908548137768339340418593437881921435408781029911218495092778855612547453873469449899525699206532417663653038251744125301738324414608883236528561370653850030371408883709747663209579695830218128446026975746274551274)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 130266100391980719864471543690093437020389979370309991092874102748286734565376 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15550
  rw [show get s23 15550 = 130266100391980719864471543690093437020389979370309991092874102748286734565376 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 126 = true := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (130266100391980719864471543690093437020389979370309991092874102748286734565376 : Nat).testBit i → i=45 ∨ i=53 ∨ i=112 ∨ i=121 ∨ i=156 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=253 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (130266100391980719864471543690093437020389979370309991092874102748286734565376 : Nat) < 2^k := lt_of_lt_of_le (show (130266100391980719864471543690093437020389979370309991092874102748286734565376 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (130266100391980719864471543690093437020389979370309991092874102748286734565376 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=112 ∨ i.val=121 ∨ i.val=156 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=253 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
