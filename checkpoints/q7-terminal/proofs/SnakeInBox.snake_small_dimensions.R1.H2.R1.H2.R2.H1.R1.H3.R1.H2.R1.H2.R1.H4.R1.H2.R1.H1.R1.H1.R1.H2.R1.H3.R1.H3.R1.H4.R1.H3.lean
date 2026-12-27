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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 2348900355)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 20341569134595) (leaf 20342374440963)) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 40134926082057))) (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 92918464454789) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 1138699))) (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 88520417992845) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219)))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 98416425328771))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004465171) (.fork (leaf 46731190509587) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 117108257235091) (leaf 117108257235077))) (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 30238247673875) (leaf 30238650343447))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47832447049751))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)) (.fork (leaf 118208171548823) (leaf 7896026202252887867526)))) (.fork (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 85232590831888008332066826)) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))))) (.fork (.fork (.fork (leaf 8043618172539877081226) (.fork (leaf 51129237069845) (leaf 51131384569883))) (.fork (.fork (leaf 51131384569877) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (leaf 85837127663781805736280084)))) (.fork (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 88521357615247)) (.fork (leaf 122606352326811) (leaf 7010483411371519295630))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673)))) (.fork (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 106113677910169) (leaf 106113677910161))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677861009)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 23642117529603)))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (leaf 94019452690563))) (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 1351717) (leaf 55528894275619))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483))) (.fork (.fork (leaf 125905424130211) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 8486322024707295297670) (leaf 1384489))))) (.fork (.fork (.fork (leaf 128104447385737) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 90067113590792198824411146))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 129204361732267))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 6862972516324592599178)) (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)))) (.fork (.fork (.fork (leaf 8633913991695749628042) (leaf 130304007577771)) (.fork (leaf 130303739125925) (leaf 130303739125901))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))))) (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943849737030778894)) (.fork (leaf 131403519221931) (leaf 7010555477762724118670)))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 1450033) (leaf 62125695688721)) (.fork (leaf 91880723694654925561987088) (leaf 97318524526761))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 97318524493969))) (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766697) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 1466419) (leaf 63225610018867))))) (.fork (.fork (.fork (leaf 63225878454323) (.fork (leaf 63225475784723) (leaf 63225878470707))) (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 133603213598883)))) (.fork (.fork (.fork (leaf 133603213598867) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 1515577)) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 33539064504349) (leaf 1564735)) (.fork (leaf 34638576148527) (leaf 34638576148511))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705591) (.fork (leaf 34638576082975) (leaf 69823216705583))) (.fork (.fork (leaf 69823216705567) (leaf 34638307647519)) (.fork (leaf 69823216672815) (leaf 69823216672799)))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 106115691405487)) (.fork (leaf 106115691405471) (leaf 140200686117051))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911243935))))) (.fork (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (.fork (leaf 1581121) (leaf 106115691389089)) (.fork (leaf 106115691323553) (leaf 7121298999747529801888)))) (.fork (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768))) (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 55530505183301) (leaf 55531042054213))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 125908377215173) (leaf 125908377247941)) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))))) (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 57730333745223)))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 128106595147913))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 14698537163)))) (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113813078204559) (.fork (leaf 1712209) (leaf 62127843418185))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 62128917192721)))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 132506252353741)) (.fork (leaf 132506252353737) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 1728595))))) (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510330785989) (leaf 121510599237829)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 48934106488855) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136903761928345)) (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 67626341195851) (leaf 52232909840411))) (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 51133398294557) (leaf 53332555767885))) (.fork (.fork (leaf 53332555767837) (leaf 53332555702301)) (.fork (leaf 51132995575837) (leaf 139103322218715))))) (.fork (.fork (.fork (.fork (leaf 139103053766869) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 1843297)))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123709890896033) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059)))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 59930162274341))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 61029808136231))))) (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 66527500509225))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 138004750229707) (leaf 131407411765419))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 62129722662989) (leaf 139104396091627)) (.fork (leaf 139104127639781) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 8855504637150434525356) (leaf 1957999))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 140203907735787)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))))) (.fork (.fork (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946257))) (.fork (.fork (leaf 62129856913489) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107217))) (.fork (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 8255365235) (leaf 7986896995)))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))))) (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187))) (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9445872513900345131228)))) (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))) (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926621089889) (leaf 3162371))))) (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3211529) (leaf 3178765))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375377) (.fork (leaf 3457297) (leaf 3522833))) (.fork (.fork (leaf 3211543) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3375385)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3326235))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077))))) (.fork (.fork (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3178789)))) (.fork (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3326247))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3359023) (leaf 3457327))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211569) (.fork (leaf 3244337) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567))) (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (.fork (leaf 3440955) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3457353) (leaf 3490121)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3391829) (leaf 3424597))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3490135))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3342687)))) (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))))) (.fork (.fork (.fork (leaf 3359079) (.fork (leaf 3457387) (leaf 3285391))) (.fork (.fork (leaf 3375473) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3416479))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1105931) (leaf 1138823))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10469212167))) (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11543085063)))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1695751))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1695879) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 17046757502)))) (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 10469212171) (leaf 10470121500)) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 12482723851)))) (.fork (.fork (.fork (leaf 12483387450) (leaf 647179)) (.fork (leaf 1695755) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336)))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 100065222246416) (leaf 102264245534736))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (leaf 125353990062096))))) (.fork (.fork (.fork (.fork (leaf 139647641436176) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 102264782405656) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 94568469331996) (leaf 95667980976156))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100066027552796) (.fork (leaf 102265050841116) (leaf 10469629980))) (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476)))) (.fork (.fork (.fork (leaf 139648446742556) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 100066161770526))) (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 139648580960286))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 102266124582956) (leaf 11543371820)))) (.fork (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 139649520484396) (leaf 100067235512366)) (.fork (leaf 102266258800686) (leaf 13892960302))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846)))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 139650191573046))) (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))))) (.fork (.fork (.fork (.fork (leaf 125356808634426) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (leaf 15302516836)))) (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 139653010145376) (leaf 139653278580836))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.lowC 23 0 [22, 21, 19, 31, 7] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.upC 31 1 [30, 27, 15] (by decide))⟩,⟨(m.upC 31 1 [30, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 49] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [46, 36, 60] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 7 0 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 23 1 (by decide)),⟨(m.bitC 23 2 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩,⟨⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 2 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 3 (by decide)),(m.bitC 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 4 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 0 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 26 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩,⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 13 0 26 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395408897,9395605506,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81366276542478,81369497767951,151742536912912,310099059052561,362875617185810,327692318838804,362876690927637,433245435105302,362878838411287,50583172648986,59379265671195,59379802542108,332092513292317,393665701318686,464035519238175,85771840229408,94567933251617,94568470122530,367281180872739,376077273894948,393669459939365,376077810765862,393671070552103,499224186818600,27651248169,55572729899,57720213548,62015180845,53959954478,57720410159,62015377456,62015639601,57718050866,62013018163,178140481753141,230921334984758,477244156055609,512428528144442,459649820430395,512430675628092,512426378563645,398961164933269543421546559,58794086464,63089053761,55033827394,58794152003,63089119300,63089512517,63086891078,34536232497912903700552,178141555494985,204529832726602,486040249208907,521224621297740,459650894303309,450852653797454,521227842523215,486039173369936,521223545458769,21745864787,25503961173,29798928471,21206896729,56109797467,59867893853,64162861151,55570829409,195736424386658,208930563919971,490440443531364,477245765029989,490439904563302,270505364787303,208931637792872,490441517404265,486042931925098,490440978436203,34536448719079703908460,244119770468461,230925091967086,244119231500399,525629111111792,512434432610417,525628574109810,543222907768947,525628572143732,244120305373301,525630184984694,521231599505527,552019000922232,525629646016633,31947657338,33021399163,31409672316,33021464701,31947067518,31946543231,31945494656,33020809345,33020285058,33019236483,26577834116,26576785541,22281818246,66311590023,67385331848,65774129289,65772556426,67385397387,66311000204,66310475917,66309427342,67384742031,67384217744,67383169169,60941766802,60940718227,302267762492004626020765844,266113224183957,266113223659670,266113222611095,257312835670168,257312834621593,257308539654298,556419732115611,556418657849500,556418657325213,538822176313502,279308438048927,266113761120416,266113760596129,266113759547554,279307900653731,279307900129444,279307899080869,261711418069158,261707123101863,560817778692264,547623101763753,547623101239466,560817241297067,560817240772780,279308974526637,279308974002350,279308972953775,270508584964272,270504289996977,560818852565170,556420268658867,556420268134580,556420267086005,560818315169974,560818314645687,560818313597112,552017925607609,552013630640314,4107749085576597692,30507002302834934255472677865918653,379611858025047785011482815,3723878398533908715133967536321,275657520292919820109484226,33945864616760112255173,33946116849130403926216,374793864665728548109258956,295012731564574974149791950,2525699939344351588941450088656,27451673835331179581651,3367337155829698736959615799508,1851340786573205404646491160354512563736789,30506011840789485172599468301488342,311907879299243541086212312,23909610725211147210969,2416152795,4026765533,6174249182,10469216479,36780085473,38390698211,40538181861,44833149159,3490025705,4026896619,7248122093,11543089391,37853958385,38390829299,41612054773,45907022071,120960507810040,129756600832249,116561923379450,129757137703163,120959970414844,120959969890557,129756063437054,411265404080383,411265403556096,394124871286943072905269506,33945864629959086248195,191337842970884,200133935993093,186939257491718,472847183614215,481643276636424,468448598135049,226526510551306,235322603573515,235323140444429,508035851194638,516831944216847,503637265715472,2525699939344351588937154498833,101210296595,2525699946428766109927489310997,110874169622,37635807919851809476890,93181881081063554290827707446968378520659747344669,2079965361398734984301899256095,116241502496,111947714849,110337102114,111947911459,102821105956,110876397861,102819729702,3060334074553449714211733901607,658865096222756303902982649870322852565288,25475964284228668315065503156441387,473913975381508598435877164,494455678061052546466844974,2535607095586705494856107430191,2535534551182010454857556201776,22068380863841420033864592079065393,2367220645020199975997378335026,295012731600610359648588084,2139382855178826834701491671349,113021456694,1911609144309427916660282003768,102822875449,696982703006230876627884922821027457634621,1911609144309572047243131523390,1911606725867474862646328332608,2337464144601039569515252420929,24989077512599129068293972283920706,2416744296976998214624686018884,696978715322273208257674721511243397075271,85080409585215455019622469322819801419,461828554846805749273661773,295010370147117758516138319,85080409585223917500413821525277938000,278084965896596592349352274,302267613945190947773813075,3050355591687630447788254073174,102823137624,85080896402689045516132031130746425693,84567363935,116242747744,113023684961,110874038626,101210362211,1709784646780773366659653855012440492937573,113021522278,66464969889521584183671066191439466858,478750269027835068952154475,3723878398533872666537954611564,3819501137640591726,3070237586602510439716137668975,112486027632,101211738481,37783490022612003590516,113022505334,2535609513438380717716632736119,37783417958417406103929,3783299521305122794240196153722,8600633083084024076584563507335551,105505984897,3367337156862788469287586763138,470277161668759962972721539,67797605706495997883648211980384342407,3070244840157428127491185906056,233350873089307347243700618,2535534551181848309879687385483,3723877189608053071708579172749,111948763534,3050424501049752422387882791311,37783526058004213338513,3783299521305122734857978089874,2535602259293131203978389131669,284130628156466261864092054,25151445801896717317554086385226135,2535534550886862543085429068184,83493556633,9817300338970708342938067867996572,114095002013,3080149578991026791500423827872,2535609505025620501424885469601,284125610047548079492993443,295012731672674566863458724,3723878399419406515654096589221,2357267556681259363553881133478,1881880445346907620353327534503,101211345320,309522645665377284733538729,2535609513438380752900200042923,2535609513438380695726400180652,1822452069906183584195434549679,20771713134083672434164164746613169,20771713137710892578834817741558196,302266581756288516842918325,3733781915305984538622387294646,2535609513438380717717438042551,309522645593277903078920633,555392668548685884668290331002590109766075,3525793483219698919142050632124,75729922594317519256485578309858745209281148339661022053994959,101212262864,25151356598886822673028004585443793,3070237586602492414317411733971,251485055297462513474933206,30551285336651353067992,3723878398533908730519077163482,273837762511939954998490193138657333726,28558900509164714133691707377095135,25151356598886822673028006196384224,2357267558304590876233798455777,2505862680440595813831941984741,24989077542822864908519858592584166,70456386216624323759461067773664432618,111946928619,115170382316,37783526090996810486253,461828554846790351815905775,3367340786149004507199608328688,30992789678531565930422283925426674,3783298311641415349487571767795,23041411585044945912668983036088820,2357288110486246110096935719414,30992789678531565930457468298039800,30506011840789780536677421177147898,479948568225676996370371068,250275687080299874030621182,80270692863]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 22816870465473189671377618097194322563730712708888295222283315401749671471731949320591454805815468711611379463580979707652268141047386234233816594664200108890710027307856463859692094351019080953826790997164678211403389256081208939638628668607683445713255071555574012837477297792215269535158832624897740174225573998795942479136457314106516848676126398170206116303746301156391342254197743424912407511927867764788027261184012629324990622799385167489098111121109298071324645412984868374345405438214124430011347558536896015862293480858888690526957086655921251605878841051963331718656593782132596734031140231463790860861003240755644032293682227603614050309143032243004204124028476162048487374774596212638018865327628647136526966344025540851321694127572327891965247953253507854925991386686441662708086694467591656971252654376695060877391321805629613695691593361134644541111669845040136382912929498357433361319993966054336053153249790831045461920120823842325075503180162720656686640598386869478045714370110407662980454695447323152600550203305195770204725295730687398807370026982061357021589179303921206067986048818234460171563611549066455528460519485731658447729723934038364491617382430522287277675892147680983627224559778438597068231245321155416489104468276496821370937189342121077129458996141522525763941449989997769476557711333112733953887320665120837466337616990735432764337352902517118541668144496651958726742334778942089839839446206854209005246237699798665988408534299973043188238374995070466061044553595862410162969257612565271328125769035348430751638330730754645205367612273480552402161223647112746011065362693415829463651154798111481745320238574394277248050836795036161078902611733849998187451896909734620204217551522712697401697342707055146134334200375561471805726788256706659808775673847721809087758570793955056984424989320067540313773227745892354947561313949592465580043108924452679300538581824370480963722960511066764732413622188918633204446042167307212054557485968093758048356508754434967145885860472577518295699336534885225635838546159627114115924038319618980557898640620554544283496617840015866001560642610191492611727652389145326744589891324006880520183901753052325932100696772316215238720299876398195888578159695751512469696422959846998621934707283549855524779017745944435701018357258660273180153886558267405816809236370667260537809337691173901470922247184409866866198786213505518353861927538119841839373743478713734865642474658172369374875849498727297646074537347047119116586655620800765949967659791879118208986070504166674169671337185086035572011761994471905881225881523093789379111406870433779605740848975304185001907161495213060655675469056151592732822096388857402932978483641826665853922497769576568043985784041952575278170223476462220391339442898141986808718352240833774277503385595394903841420823327621665869965772332098285744178659869309337948037169705356311177920294266780786417882744905314709457030667404756705013685437095051993504143841341184773294975663260559142066636324624822911882486381446161161753100502655950958289270970564559376102235728582999416208845268495347002911944891190775526974293480562396313373534340416282260737935909612564431208994441379110877330968791487835962152744806808233500375098116381846705053444322881544216659005204265087177772550483170900379724732680717947332357134811777067219135018322544403086299231435394040080721450995976849135895818252798587004001884809730955241181315334144551547417989941006855044263803294640087315987252675174195664881888549517032760826253236465467507892789609756019958463959861860264730425212468970620023823635976222638556715637551400177104157183936290598775966941121304161628869534877943127178088490338798107075387032726492160990152583091848713945119002817129579767669617380979431074281632630395707235185606607436862610959363959604908682956159589886234187958125827691651378094618675121338917680182613094521077112661006374521945928160200887553163743914293570986596842041371061537288263049485110654536005648284289188357482939589759029691948448809126105411951361070580750332171393518764361202629095289002897966783040961855732777442130485487022823712212760466963322823956974081135572936955015487433282052150587194988023072324206702441883849361396255300051159162158055426)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70452816175774495827795735522111001089,479958604479581744309408259,70457359891139638563532955323616924166,110873776647,115168023048,28558900489821458225924685060149784,33207868737623362900512,116242682401,5397411943328352264340736648421506170493899301,1938453072505124126963317885607733932200491,461828407164757958756635186,30506011848043778176258149627236915,3783299521304960605267365433909,757359659109303854405656364064811580755471330905690684,2535607095586705494845100036669,114097164862,2535573239317157325638770266691,115168154182,3729380746179875399,2535607095586705468456820970056,233350430241601706659713609,3723877189608053071699988222544,101209379409,2535569612687524721683841454675,1393964742534457072851120908547490946257755,3723878398533908688737902826405,309522350373275547270026153,766340219645065037891678607068880917167014455104902060,29856974740725743914825768682165166,30550618566386754687920,3070244839271966393151471260595,2535534551182082505856134976437,3080101211478870072072065389494,25232189124438297957444504305406903,3525852721765523720893554037688,28558900509164714133691705498047420,3783299521305122776637540635583,3783299521305122741453168022464,115169989569,4248750463800889492696113746882,84567299011,379621450313938518376616900,28558900509164714133691707108660165,3733773447659456241663342318534,25475914764209097614608468057953224,23041728506161468258095874416710601,30506011840789780536692826153063370,249905248999747463862172501622948336588,30506011840789780536677421714019278,375985080566203897487365073,51428221577890797899038404050273383265635875791292173003396081,81853324896021470419630468301218226099171726234615,22888787354754200566584155106556995957467242288542402316463939904388013786212124005375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5109958824684387853812647329124635924102690511677245101803920448357911659032864101776424315368943808374558888503096563703851310495508797288693026463829494480065755486111779585978036262486869886951373428360583226722077951453962199145308571435437839509354419102710816809375778450411338189279123104449472806127256869981144443318336430256292098936317644352770030172873170662877890661359811716358955188852675062475777529679801771742874441976244613605068848498418887351386681896413427385701248147669463365491215636047195312864070425731701305005263687159011654397300587341964660758428246193133484523562053782618857711856754703342199910260681177295315493549284574530831718839276026798364717822014950048422693486267432769197163699008841029573786805999132277008185293925937321162499737661545336448426269372897329274741823364852136389602756696821168280077597803432912224649160056566318321558195000685699118648361238868835866826217401912279520964645772066681427740284639238749048537425760365190406352209636630074088033064199660506343520072369215735818461987127950811891097208276279501076438145310704640211343862375587914701867190055915454937325795771483897224569779549379298966133707906453995426290596078548910624637026451246554498884997280199124556073267055395157340738828889110986307662245709458794889084496763234434626707448400012518275077405694792969274386061969398413864439218090360785436882421162323421842462115406174889933714784062916263847828063632143455213592920691412398372803796594209908604537373356989945872920578399137494996202673184950401033601739810225293878428882277242635503835305230944679562352360403802330728304327192964679738116615526214044993769343814329393054311222942452286318092748569876450667355514872537296759402515407653737830839356634735808888559063844748157045046610997092601355145600051136934583946748889293722715371320259110131467969900543196148207882403272878681813352092916852590393799837063280444853225519900812709407271286454188517336394973944950921935000837395463382421544251967398710168473965103796208763219617565736967626332677003968626496251605752065411751662605368476744775638392544042268514894827011935912289586998610651987824329609272846180356187309172271805538660986261872263659439480300044222920821057217520722680647570940280391123494269997713094269493840622807464812448539191126151981513363423941489326941896917570389283472519931872729997209609117919054946715430339369587254305660582530309965589957173818643575983086463843053540843421265094382322763692622065386194134410217027740608706042865917417506272542666052355707638643842688888803186558614244608924950995569278117310636906872832695927350731131782978353013692230881577549407119852419625758889110305218974764785312727929031603387992027469121298554874900387328895492981558627178725504105956009894444373331668980916829366536151967827988236249447576926344393043937645270185194631944335250427517196675940619433443490393617893297155004399136792165372138093290716079068739441150184180527525455183438642561889)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3367345621852282965716307153979,124241644672736649911964044204494490398138194072636,22717170333585490824875045145941160,374776154674522877107836074,3723878398533818651929728488625,114094019762,110873253043,2693923160129055651053305205940,109799773365,461828554846790343225611446,249922448552422044946299815446302037178,309522645737434884140307643,116241765564,29856974740725743914863152077509821,30506011840787714231125196656088254,356648170878889568489379009,305895129976429694563030211,34831632655246777521349,3050424501049698372594478257351,2535573237251068064956504904904,111949288649,374784861591768861665694923,3733767407458171298338078069968,189424401348636873194902144500269454550,691534197289090745499707799550777822418140,84413117695186279659306161701256828125,3733733552221550857218802980062,3783299521305122770042350179553,70456386216624325530816945786311742693,454574999821002989960434920,379620269776376397172643049,275668146031837441188992235,3783299521304906568672933287148,3793203040733890052314860623085,116241962222,114096772335,23909826915584906826993,4576057476125529333,127895220419994674564521869248765150071068923041014,33649779844097590301944,26861378024972473799930,23909718829193849738492,34684040540910610683134,33059484033738884519168,20122527447360128641001240997893380,28272977366042547902700028383299899795762870591453850042401194654670656776,253897639031031344501672564474706105609,212794558696984766614902026,2476113429001218344082526770443,32321614270791040505101,3783299521305050712447506158862,256314707179050564649096463,307094610216265481500693778,224887063195659512342091027,34240472037204135482645,102822352151,3793203037191682791817545258264,270826244341085788651361561,37486702611429177890075,33060384698677232178461,30507259758095331026126583596061982,374785156793719442012575008,3783299521305122770040470344993,421300193161394363777980383709815521383503116911912842732991026467,421299991975286958298484215292161490800762655425133194216182519076,421300193161394363777980182259330747341411806757531213147934168357,421300193161391368795571475944937373455136077168371996336122631462,421299991975376763921682150661139649162546451700300036072828966183,127330231038771996472826602923333837643767922668148583165447722383361863527521666504987944,51428270755452982664522430239217114490103637326977868139730217,51428221646741044442736131763970694920072056834540750316639530,421299991975331857455838511369974252779724193393559680513534727467,421300193161346467445608064400741238523389549276168428410839110956,421299991582968099836816667552424651850283504418735978937180362029,421299991730111620290834473803411860386841176268528715277192795438,51428221679672696085724900052982222297459994679847086491833649,32174472690159508329778,30108185147923100734771,32173968282603196323124,32174472685761461818677,34535655966782998517046,33945288098829181195575,34535439789602838222136,27451890065298370401593,34535655962384952005946,31584104809011551475003,30107896891158669956412,31584104822205691008317,360268454363168795297649983,340930363831959589640279360,340930363327552033328272705,336094069753274360757032258,319167042423459685991585091,319162319768746440194659652,355439244338615427194230085,423142632894712303955416390,308303831273901293110203720,233350725623694065024931145,253902021312832249476519242,406213243949297436000261451,454574999821002981101966668,374785746963422407639733581,1198400920284492276967687263566,3070244848864345375677988148559,3723878398533908715125376587088,3723878398533872686328894494033,3723878398533908730530352502098,67796956609947007405797159546214552915,454574852247050402700891477,493256788495342665231177046,493257378863210619048629591,4090296559280619463344416560473,4209121874843481996410426234203,4209143638755366494641562391901,115168220510,4248735956100614165207198209376,4248752881947676631531862562146,113023030627,475112864947218479671547237,475123491568991181428036967,484794898125908214825686378,489619974782594029768021356,109799380333,109799249262,51428221658715127535794180961058469886805408848773080893756783,51428221658715127535794180961058469886804228257152363482453360,51428221658715127535794180961058469886802162221816108012672369,51428221658715127535794180961058469895268037160028074793112946,51428221658715127535794180961058469886800391190137900007527795,51428221658715127535794180961058469886803342813436825423975796,51428221658715127535794180961058469886803637961342004776801653,51428221658715127535794180961058489709562220643800248227337590,51428221658715127535794180961058469886802457369721287365498231,51428221658715127535794180961058469886800391190195077029172600,421299991828224261442504841603861776676572826661421792483545060730,421299991828194327696719848715742587905671548110754674316794008955,421300193161376397171639019425119702454816552180652147299312866684,421299991828194324773225930435650496118326103933317912275455448446,421299991828212288821091826847155852090423214870924762288059979135,51428221658715127535794180961058499613082534926842447420331392,421299991828194324773225930432990985312706282511690234794087290241,51428221658715127535794180961058469886800391190137900008084866,30255578934535570724227,34682797512225863112068,6277859074216894019626061492790570148490993934866845144455,6277859074216894019622737530355263750396834303588605236618,6277859074216894019626061492770748600752592474918362682765,309522645737428285192541583,454574852247070182097589649,3723869934872273547237672064403,19797969280834683930489893802907030,421299990822787447265498691577977808598835609254148974609054438810,295012731618624756815861150,3723878398533530386369204688287,3070237586602510439716138194336,421299991288681059658104440884328577861008436379153915941704045986,2060145022143449308805405611427,2525695107773648276458404779430,421299991828152416578927863228034047264333980342238373614213010856,34240327906621554660778,3070293205897184004040505759147,231612119898493680807662497068841645775434290274201981006297761959194613257644,3486308759976618438091416278445,249913038346299138246847887147439756720,3070293205454462146271476520369,28272963854800208119112306991917681030759625885417926994066202877391934899,26861594155954623845813,696978715322273227600782983254887592302007,27156778182317086840249,3451289533458694780373670356634728599259029027735214179583097566533051,63810651965122397204138449283530167743,1049896470536797712518548264387,2476164203885642158507327034820,222468326869541567297983945,9220421119245622115292469123142331844787810728984415114699,51428221535984795808765806713523399182894221970344040669255116,28272990846016484177857264929650674730555732845715887564633353644546594253,3723878398533314149815147075022,2476167837747515523384649094607,162184964348604980624268238839980660177,264782796933714012697236947,308303831273901288814613972,34978161647371867461077,411048357058066173695497687,373576969906822835255121368,101209118169,309522645611320888891643355,277153449070441320806481346283101099486,85080409565402373451361176314947868138,5709649634589860699391478786239914146945471983,2535573237251068093547833759216,85080896402689045958799755536240186868,28485213877015359722999,25232525848965277569521101042521592,291384330143556117121471995,2337514919485679563320578938364,29856974723800044570495395517994493,4120010748181735229525384238590,5397422868256819681221169327517768905678165503]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5833193556041807525986781820519483271087765104192515356336778606538733335609196505538949536264035747616605381368070314329484393425255126296981730991571417475987637656973345444464626096441475898309729163242583126198445327270526016038521870110121962604369691242784263907767862642892586677854118616062623944568076344531199529770299398421832495373292399594199049158750510102941567531131762864811103250862930251134475432055446118786506440842880723148326502592039904597169458443684081081510624510829643743360037800210044660256821609817057749925222165402915821748066131297923973602649857311605580831052964396435061036811109917040739737624311571404511391840695923292064227027395263513177736848018787244290608792201226006989010360443417954171095348979263082488547002801756671907911202661022052970529462502166156467432165832809852894168919598790114503118553431835441965474479412959266782109535670615954869705563647569025955034585780740252956095733575403983118690484501112266409012247522142670001477259952125559118649109149648967239841385808541511690097438303141406996579317950093954565312968903652327098333743870277850667997209768360579186001558701692728376038173909314396027088218269782253917573775802958451002965037148950615428993822041718141391594594164326959260944524637477755160813828261764825528587938859786414139737268755289273191195737620143007968033518210169772297667688817896389871770515918916062046193656101424956309012608203339883209888247323507676931557121795190840931012798000315262566156721443501454535689985157654317875037690645293445646421258666705459465048557552666079045837731638733288793012361917487024539664859520066504180668571587270106778367889827276717360383067710759817943306061049127229668561252110967219994561348597828001138655030188216083285916641247702212129284113949443453944836480045060780251301482896310669600103487013365164795948143540136793589768659565743078668123808669344439649108222470126469773458194028299613746490421747278605001894891803997130609153687581613971516133910121055726090579523351661696957284238290726370073515734234009683076043857102445876389016666938444314517087667353835052090794466617214746703912265494317656186780952294809807371479314273202454889475428413125318043505166808315950242707329661339165977720217567654959920920671066951997643550857071482358821947618829857181628278138248084133877099290670526722104592986681681414063495470786765642861645178202051425762486170672798964248309661328639523657890938344526460661549292911524939953432914268797636167337499101817968957741507149433995676008517154500838416054631654937925061895537396785206985480603922445204545652104388791718623755420023719814493892670487240347618879176450551639541611687161347196068512765082108521634847365867386371651131912623355000797588927648893116180152152314462912065987428144455621661241824519778043590693675527938700269872405552116515324229771222394921818967238997014233711891224583194645334878402549173458903567218893539314311225741218580023443430860382409213381553352814703014352889323970392107003386114446392587636755523488728219247933870102920363835866396571807898255152333819719348882974098624971759036655578404378294080138561346868234093685666427263004616153053550378491264237623913923988484091987245984621940484033047712009748599169761029746326717277978364722880038249323543971273042110472161514298089145124303914900515612573835276159914144821365070739225902111664111673892769498934840124629852346146906299130976053769197306055851323146191145744419807063886051625174810746473453550919164221286041317226449123191292252522855814911848087532488458112748888083051061235797480968149)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [80427868072397680304756257846635304449,5174273840196140618334971227265175119138002434,82955900419,3060299007143878265346250642948,277153449228916991009307096971806905864,51428221667700440360329908852215911050559538123662045371307531,37783490024808610928141,80426732138609165279380033112810231316,658865095573719212305854200108931993081368,309522350535433726526887449,305890702469599640033039898,3060328028448395935792596391452,25476925075620123726895114026456608,3109858921414632362678089487905,2337514919485481402737951381026,3451289533458376021297150899209406335223694875079829851419853773477415,27599608148458812937769,3050424501049698372588841571883,22717170333585195676965467746670124,309522645611320897482626606,287759176754973586400646703,51428221655725991758058055738214846313403697402784631775172145,275661947511497510402856500,2535609509748491449034037270069,17039685887048791119097532441885587752400950840,696982703249649489134464017534816590239289,37045314008291889780283,2357267558304572857436169508413,696982703006230876627884922818824138954302,295012731672674566862411327,29856974723800044570495395249559104,270826244232986211777189443,3060341319843217151682124518980,231612120033336201279790638390078347298283267334463436423848501565708228236869,307094757591989314265683528,3451289524820274782967665050949903890937319225896104555168315676694094,2357267556533577324573147829842,3451292827882871579794539850782025015941499410399702185869661806401107,114321721037147482059984202967483029076,13955308070362652726132898336478805,309522645683378491520423510,28042438110221288937048,231612341010567037782454008515972244519425023619622840622424298899624699500124,227305653569584767202825825,2535609511666448367960056043106,14929656121781454110424799922886245,9817300338970560732908300782048872,3733723879634402301873660237417,295009779833293012843763308,33101942368427631102561061720888941,2337464144601255746696218023534,2535573237251032055952574289519,30587141469531504705757496295855728,231612120033336202685935028806831346614349769526335452112856560178414644237938,2535592586705766442870347634291,461828554846816746537981557,123626479682905264308842688850356737656,3050424501049752422387882268281,31288488311733822854779,2693894148418124077380078540414,502931885031655350696646271,309518217960358043091506816,10884048717309465617038942704171330798078957192,421300193161346467445741868871932422262238763585804318579874993801,309522645232919560387008139,2535573237251068093545686472332,2535573237251032038360120006285,461828407020607583086941838,2080011867345974132072969990744461946951312,4050661917871631396599383660178,80427868191265314913304215336900892311,15543241093600097117835535373740432826736745894600367823037893978191468812426573911705,84415795567535305761764876140239885980,188758245887610907264672341348112570015,231612120073776124494490817198315843212387832416473113739926559497716481005220,555407955725550533873889756378362844354214,3070244848864273304883368335015,2535592580064145890017490769576,421299991730135566995162140647726627762825232565805777731909457577,28272963848218792589721685045630842841530700802053506221502212955287459498,222466703393909317098968748,9817280530721006149050888811746990,5620305079047159135321445132250311042361595572,421300193161394363777980182259330747291891787334476772893619787445,23203690676168342795868127764092598,3723869934872201397276067010238,34241282748907394602688,374785156793719442013099715,27599554059083795338949,421299991877282080239470028914522433742773930097438120561364833990,696978714916545803743622939935099366971080,308304569161698432016258762,20284568800803837126079475362961101,85080409446566169586263853060223276754,224883226723241147033622228,658843159579349969531205120253056537892569,20771713137714582828477245588117245,51428221706615112457852237708121340868494062499553087537420040,51428221535984795808809364186285182570916428694162321918269309,3070233959825051595825124317054,51428221535984795808749468507126332006825056972935452079036287,2535609513438380704522493204352,2535609513438380717724418381699,51428221658716223171378558192480937017346880598151606764967812,3050387024349290319090063021957,305891440483358999166457735,3050387024349290319090063153033,14280519959915987949061865262421900,302264220284781517201020814,2535573241236087292592080787345,31288416254140858668946,615300976753017211059428764651775691265940,421300193161391368795705280416128557193985291478007886505158514581,17363565088512509717354553282828183,3351078359224915865,15543226260448012701187227513298300060756056896862237934210699401003472534235552028571,28272990846017086681538159664360231337463710412322115632276146046190884765,3070166259093691409269766526878,37340623875897427892127,26861197825991664900001,284125314881608709078587300,550804898609266247932789832295062168526313796029454250,3723878398533872664338930374572,309522350427347328759076781,37783490022612004640688,67797524626382444011397843746247808946,3367337155682124784364033808308,3070196483124643542324197758902,28272963871258066103686892929768823679147170455980048430034098042724292537,37487062855397693560762,478752777568851908727478205,3050424501049698376993330567102,226094366260204621716723648,10304058361208794047365393947498436,243021246520722781740603334,475123491568997776618756040,8337122987065711436386981301919025555720156362678714111948,233348511491954676949620686,1911609144309572031850236909519,22717170333585490806856248589948880,27585225980556892053241351174395858,3882326258719940343936451811284,28272963835048327594241498832895713688660790941040739962825816293678389205,5709682301696517132684382637595283649372755931,3060255481682175350000681490396,6277859090295240887387545658250050975988685971113540720605,421299991509408312413440127360963555192442953743130005782442416095,309522645467177113512548320,421299990822787447265275646010378911889058268391619823445237700577,454574999820961199659194338,287752830210208947914610659,2535609513881102575493447620580,309522645611327484350404581,309522645521233511772428262,2535573237251032031761439430632,233347625940143951204358121,251485055405562098671163370,2456363213789078203247221774315,3109852876490368361153159927788,2337507670653596717376547756013,4209143639198070324804252407790,421300394028649887380926112686317582917953364465105213095901796335,1911606726310196707220949702644,3050430545678742395942117087221,3723869935610413561351290263542,3783298311641415384663353432055,3050424504739029172934121658360,10304672454429650288379272804374521,8600633083084024112648552952436730,10304335654941447557899518831368187,19797969280835568923860868998010876,10385792154261403704605976006793213,7789386226204146541703005213366270,33831970449157917228006705197619199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 125827257050938859790203791432946656096343621754238434429361688540180371602280639136198638174171741931865144725974282435155454771706242014535893418722737336972135182135562183806920875819621458913917270427081079486467415563765895447022805944377341456731767596901945541036441731076349445241072964469057464391541590198069578997637946325753860860189857813040122399425392650137321933226393482304563695981637807141365507225440557563159880088221245562234662829982705968389759112110532465513431394815189880871275797948494459302143998932500088881159233216889847092867792453330695789918479992699232401855267654386555705931414486465867124053084909600397183398431347758387591279755978835532841896428688407951358573493082178734047825308385667293036441669150723637326674524572156770496635297396430238561011661144708119681332521763178800320264517351750726318004979850115391744399222932859820242965336191731816052746553198943251353075221085960222011482410708741893914872289298373921614920875587593697360007997812674049451721549642486420355723135817311614636100824505216570928305250978004790961481407449500203775974082715432234458317214796646487335282384564467361977845903041561806083601694537357745161467082149444989716617312727028534011279647942090380152716771146957258862611167464143827427111124856350367219984831378352674516093233045722573062872293434573764265334360066298522205472117195757490661263945017478164411839283830072320056157936946041622489593687571952015838586368236242208667635926140810020597486091441143753626186274332849073287811740213622882112306723826054778920878716870181215935565238578136710408412890409828872867285194539557670542620145992399008799418465647263750750192209705598051285028554569611003352228105377577342110887828408510553465999429903800246682819903529608534818182411607130630432362346508563906239340107911232736390399225164970566924475715656722245395096207969273618820872250966638516527656435692050332396758594709263697268779667138897725991229113530452330937172400952803281862860160436155015279580779309543208061588037182085376180802228032751722896327755400840989802091952152837318228126424023779667205625938299053141675961344313787803917614526278245576310604702062038260860641046170468817520898884838887310464777122971111552835369336765436089746932479587927139264765629005961551573043983235317127352053173440220612027538173619040564569951872679296174548956972818854367196327685854957892518561237538628088498799927396336573069472812591811553169332860163487514151173188638407689284207590017132300870190611891516437575521375095774700552193605645825444867665551422594325418598816093567954365132943516348156550182528420802337351412580369928649283082782786947419484586064966681304397563412971073136503593465467881658386457953948607622874347125264450316301773368547656692499196255353549147131310314714510905509164596961526350102585730819931404347182059351292635621694181973765478523453652558556749168591696631674103060651363084985193270910270906641548740829036379444818605338604589986999274694941128418355330157140443653455008128105586392879158107178935540594886661023925534190017520288683615789652053417369240532029039067119097112921260129035984314389392924796926605304175846716866893780094877776144958671668091172067722192831907514548099715751140604411990577220606958946217638714200231938307923875571537808846061003067483252850670892019371729644505703327602408400864658793381390699879987650814214321401124647150913778439690605934689523183114617469316394615381052237781679099641727222900953818942458177149016905729885261144874143832677215660275060597908221777613484517991384888)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [13955288212542417243650415401244672,33832128924828120053757393903425538,23041778062452503310179474363815939,10304672454430092956103678298134532,15091123008167146522075523541243909,10385792168770284373316627180754951,10385792185695245956060604315506697,84415795567515960144007297550290393098,85080409565416877166995646704291878923,80427868112026271033429461185101338636,253907698650631607918955630976775788557,80425190378337409663526048580602992654,80427462463830570631743914838069909519,696978714186309728532488657483610155030544,2080039781052617337283866620197561972004881,500954137036049498684588010755249750546450,128617809089700860333219428829049656055407378110487,1017711554404873293105251045721857102048736365873600536,9244375313765968602896380110397918853172734368122965006361,658865096222756300276205136945853451868187,1198451699891823006217954695198,168824288417713191047586524733266597919,3451289524820274782967665229393981092204835664989239091750704835336225,28272963846573689546160350137878675005658591612908943723862533899883517988,51428221667698613349478774032384417595304333133997306419746854,305886274800611404637607975,231612230582613969194357837914569948631877251786230053103004456743000780183593,421299992220591001254814766963466250166835089264418422702833276971,51428221667695689231139625722249023971296838120262095911393324,2505820363166608626792581732397,2535609513881102575485661976622,28272963854799404037044068106787537861849996857717590646472018521811720240,279289906552890390252820529,3109858921414614328486222698546,461847149182795861154797621,3070244840157428127491186432054,6277859095409381444669509015534431459574907629128062998585,421300193161394363778114188181006705122352331221548732902026909754,1822460533715320677875035838524,3451289533458694780373670356634728599502457563104920454912407227471934,2337464144601003531920529037375,372367009952535204732901441,309522350085058363916130371,4090296559280673508740310440004,374785747035486605189781574,10385851610443466391306522017339466,461828554846755158048348236,14929656121781454110374215408588878,2525695107773648283055474546767,51428221658716224063435592711798368924350001046777696477386833,3783299521305050719057461844051,37340209683300512241749,2535609505025620470633995999318,455782891505944617787627608,307089591747032961061230681,28272990846016484079771561445899425981212934200308727422963528125790951515,5149866564130279539921698941680989568772739102561544227268749876795497,3783298310312817347042902775915,23041778062448813961316353404704876,309522645611292308568741997,4169484819863274087598871451758,309522350535486500937537648,10385792183276066169276841876658291,379621450331966117467986036,2535609513880958484486842882165,18199259295180862886298241711057086235334219896,3733781917667456036819493722233,80427868161551126602700460879222708348,309522645737445878182713470,631635859755516942799583328910709858900095,309522645737434879845341312,20771713137712515982387503269484675,51428221667694593104911627545060371207672300907997353961986181,307100217071619417765320838,11329998273769535911685722800450438362588387467,696978715322273227605948756215245447370892,32322569069099636365453,249913038346299138246847882733287086222,3050483746679000834445918476431,2052668318163444066229437635533237417285780,16816144908201389901719208269069458509660821656,307100807313386580942821529,275666374730075200696227994,114741705684016548300411384215042643276104031049889,116070898748993955215153315,30993245275525609444835444854233252,2535609513438380717723344640165,473913974660849086315436198,461842574390338157274929319,1897368297558605621662592052052234868875067474768970162723996216552025450335312047,33945288098829181294768,3793203037191682791815397775537,70711551731640905186534614424254286640578348651454680978561214,309522350085040771729627328,51428221709602422295200224218533470234732291510131343765149890,2505823989944067470680105851084,279811905220486822755186775288039217358,296215310965552139463989459,10385792160302638583755159471167702,421300193161346467445741754533733579930860781710382227403862055127,2535573237251068093545686472927,3451289524820274782967665363231124708336293842275459790881681546025197,1911609144309427916661892880623,30586745259802338931347782088923464,10385792160301605530009855668820301,2535534551182082505858819594575,6277859074216894046853968083076279267689646800891797674390,309522350535453511024810391,2297893588215584686489217571243,27585225991437224429773019115297214,1260185640645902907242815071723523323768513760994073073,6277859074216894019625396878772836796756255533216657938932,6277859074216894019625396878772835587830435918587483232759,421299990822793435768814504994798542073948474579115561669573843451,93179338507498296767347331019769021666790711073279]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1046747169982732484042739001950457274750838981876741273027205320437897996908179704185427727303939973234052712986338874775790889674159598499832538101742484430819855435368405793936619253786514557883414590528436228904190286627454738270772860321259346715756052381225983520127989063751949911954085251076674071625774686648663253594884752795178768707628471773629713923755578724073198566569552224785281477723051177180340748870865430088733225810154311447429124938368532211316436964157155567578008484095280686149205620565417592426119202922454084727319659431501488185677948041902218617016336744873149123159347124097500883479765138631237448017822907394898906081255166771756754463852876243464272716161940610921016921097493435722082154185057563863324610549643014829562322644484432363876286123992708994230382077117009711213914707742552675613370672691447604499107704113703138906988049741045976490129228899148342841982122012300253239704530480689312006411338683481236895891039274948714309315342046290070079430098266084220846710641400183588507760359881805867077550830735477428244209817663142707289490248068006699232452067374855517924690899423987196610392819214834157475580948762594174226180711913345574102460780125115567518245819583739698354167477068544670587973347997041597821395356515944137922326776217099758446360499965935516596268812213819230876421581457124349791912038803729490322707107440583946023014839912808330882711651184131593752739728538572784066952648713847150416641110557961899884536872447249726113845598399741800331797491143842941881587978384690142957430769582839521111876268767358423538030349903462249312755049152777227706146640200498692873463618846367735390414581025183112293527235717308050691639775596916417383911105486999310135658448463181604493724280274373079675096643341170236883326260358741909189894593040867026810577935502059077479631040756163188668535021169881478384898376691292245402292841478570587833399186734682546487208908780483516267350011758075226929630193915999678790126444365149750933258130134086382374281050996157952765677719918814509616921636590796110402459883144790364159307018181757465052813525616544967190301553501760443705099561470842344219367006592354817234344872254095635561073789102877213221055416810191841632430390220605952739892222705041288988578280663802434804128890686449641954542958454616682453734982597773983526946255119050553063238015798553397959547568322933354600332263682988438701182805290849565315378844901666955849079753833273254520467250066749478767345605198260022122465564851318826530916854925084529987802948212736046709418484501064827299414561940214000272192520966622244217259831874722593726167331705327766425833360513948098160127045726656039616794221220080966590631060928927254087614052985765143515432685676841041525085268927603270842626072326306462987730859143357757294545436370902369747308718885736270021530458492919800923346272010916990795675441785123655224846350657832722555529115344959206635392439695081439481382235863714552264010763337091162522164437487723804444483498012535942730427891772790794360141897525034890340750013274242877099142418124625134432999475020032221422236275250129622211327734885357250419877692947718147335991254388665561895727924212733356830594823469655148828145238618633064509438756995529689882361747794)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1911606726310088612032457251344,309522350535444721643166225,309522350535468915193944594,2535534551181866324276317559320,81344895513,2535602259293131190792571591194,309522350283243142510418459,28558900526089675518206931089725981,51428221679674157765768192544145440840858682275127384203467295,51428221709593652794732620514768868149957248941255494324328993,473913089847716669783808546,51428221535985526827275090956447830243967648463924989500201513,2080055731869835063319260601358853244459562,28558900518836120726630940724337196,84415795567515960144007345929339181613,461828554846766162560096815,17039457281103517191905172524761136568833284657,3451289529842348508096596504480136713169023478823013963800674496289332,85858135926713100496355981955526666785111087814138378650034418336214125231439133256461142168961784378,275668145617477685215926843,285334240503053958723574332,85080409377227021309897257387905948226,85080409446566170472139975737039690308,3723878398533872686337485445702,28272963787327690899432553056808973133821476961881799891982879059129539143,309522645737417289002293832,10304583310648117730904779124873802,139579116047406914187329197901857014482057622166091,3109815400085126236027799640653,374793864827864733374978639,2773169452988929417928004311635,3525789855851890215112350800470,34683914569881133914711,3119711666549271614484414110298,10304583293725074915864007892965980,19148912316906225125729595191335519,4209143639198070324807473797729,3451289533458694789356424795079790660511855466187374964472682619738723,3109849250008075445639591139940,295012731672674566859299430,421299991509360417543015514727289536961533701239147037571075676782,84415795567535306647334745246839347825,170161874024140937125914509746116139635,696978715322154330954464206320450073664116,3451289533458694801331969211369209172272848985464598027533393876884086,3451289531047968880077954509860514819020266987516880488764526868961912,421299991509360417543015514727289536971452940835712026922420935293,20528136015681826742180037944318591,28272963858093627714347966987083877587753220029827429437330940124139494019,3783299521305104727055732284037,463037331867347931431344774,2535607094701207722917373581959,10304662521891426175033130036927113,3060341319548051223308169190026,231612119345788443848151474641379107890509402647151834092318646569029637118603,231612119345788443848151474641379107890504085248222504095844129477260069706380,1536052456265379777562460854561296912197206240693461929836489990910719399297777171692460907149,646734719248769959362711638209555350938611074522691535810542574222,640152701019485135194091761479325948918680131060157216357148138127,666480773936624431868571268400243556998403904910294494170725882512,671417287608588049995036175947915608513416192364829389322529938065,651671232920733577489176545757227402453623361977226430962346629778,659898755707339607699951391670014154978537041305394330279089674899,673062792165909256037191145130472959018334848372828813624120318612,653316737478054783531331514939784752958542017985225855263937010325,1897366481680698932004056880262177651839134698906313771662824774770745109610470038,231612119345788443848151474641379107912290132586123079666977561227580135316119,673062792165909256037191145130472959018392878140516074901351897752,1897366481680698932004056880277146352099261537176209060049925975372769493329779354,646734719248769959362711638209555350938675154380379719174666459803,21371255180964700479046085031938988112573927804697562777867506805809699111939126532764,231612119345788443848151474641379107912298108927752515568506536314120196790941,1385311794016627807178595873619002928279391592154770092537722920225363457791789699584466492063,231612119345788443848151474641379107890508738438861577800220219828070554671776,187506403352707492378230084785314736158607529635277757031480940477826857691044703113517752,24771548243351969000424000064785129749944816107664687789747605116804644389699313081017,29856974723800339718409384119147195,960920494862081203480254066445044883612118666059338689986400717089204616242113594616445472579530912897728,1897366481680698932004056880280139507452602338641137233251527445557397905985444546,56377825827973983312579,30993740473301988494159119545899716,12750606821310380709768534847269655013445451360275438921830299068525589383345965723217791530769101,28272963854794382233038150348511768279250510853871196041687710915851983566,3525799527258447132141183703759,3367337155829698736953710189265,1897366481680698932004056880262177651839053026483926272619087219861174295048952531,3451289533458694789356424795079790660268426930817668689143372958800597,2337458097758224101335254604503,28272963881128079555955948944300766410020957120733203684040471977378847451,15543226264069497421748981079653779583847233335627033444534132030405118460040400214750,2337514919485463383940321647351,658851137381501042017714165458304762813185,3733767407458171298329756572418,3109849250008075445639590812419,15543226217928285650977233963107759323500102382143835951009518075755187836689698233123,10385792160306032856728919042071346,421300394028637906721031052484571145812021882655567082702738168749,124241377063805567037165555320165036206519034190767,11419370061871206450461648995497010705193540542,24989770877510618382322132088462283,231612341010563745768757760447973046301098462188019532040895538371434867497941,573444381059212727629331288339579917135066842572135398213358981512161981141677368742004507163624859900910,1897368297227254341192576659522744426091458116911285405969755780399993127018601471]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 179337181597439543332564356890733687451368392360505724389512501985136405437971943945963743556766546132101592144437567654892245553733181660634301907395397134617758160059112943317182988177478110967551268505615046406326036335291792382553366311304905497074790623224197236377418365410412959798196265249751766875747537495602921804887532300538421387834987168271617881349054589304957583929752643983089266264130758913069448953317321310706096752277752823440820345707309337797853174639266954560087350279982085673597851822732715219567432697791704512097931654133988406946775531524225740561246872791666964958932546841701115564690992052931488437459643269979843312081962808679511069907560826022539729934882778017808455425889741858422487778008334384708364680219661671059059427908712350761473234466653622789969995569014590205546842512824597163836008241039553734953987909848675211244194922224372789301557168733408387284355552170364286978380950066153206204402546532517279212479930996872296529670982975006934981271748107799030348695388299791743912472388365717243321520966995413927113429133571550088889578219591252157041966702025275539557064311348136873141963222077045132484588740676531597413626387917295800529805606537481022090616355792958119264390787332949361930110328882767641063156387352159079493263715749488956956077736368894165291103729571583482362034831743305049689570760186006009185111250299295783164057299881282199624856603063450595686051515950135787751425574261886536225033242804107401285382719038060209511026835695125947084927228580298035159386109664584716100581861962954091785368156474249034341786453025323386344874734020419138113408952499198774418555335109357465577345313831626388307307723562589347360147001554134150119512854613596266202505286366484067186383690782246587277984530849898075203501698979040262592441268882189837671920421487299303015193013527005315523462090035721795108882649095274444314482074310310735639357966532678924058746175424361421390737431246375756264623346840034048360216550608060035814267327819874449786537803367016383320198515176886690342275320410386546233088698173008561861172795750133484889103275974613556951639332396709380568146451434079464635604491844805498602303611152131947682364018613673761445245035998717215249293434499064935935672100782160193363022980127902206970469698084697103791021042293157172029212802349349526322627669858219564361069613142697940024486186896980821093424914630183625600361903849101673524689600038361693619477811338115454789135783756552703779191293806649251553908471216506288945449134345873503489259037528586991466758268619054013253583259389372620372831942125857671164920808946036965690963738071420386445876908962479817666197029516845842344699907916352158961312715058277983016791123866156953239952797011422987965053479748621370971284616080886410024850719800715785835128312600759059003526501749976896224041174757685839552744547924242843848344826995106993253589945114044455920585377446881968806804457138328724610706240469658433946966725352428844240860159546277826629281166377934917824592662408765004281889774570612718509692636170254708538672264591163088708024430196205975118202615996477407938049307963096696554029362009312128045330450489150922922178574304180)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1393924860663931862540082253182269459700752,80425190309006722391724822271349267506,28272963838344961065598603344688112631237668059312246792695632947150462022,1897366487423019302276112887758941979553254644281005067396187019380673812087315537,30505942512520507732433790361705554,6277865082452266018406019396850036767304143592613297396928,631625222361400860412625312357990850501825,5174273821584839267129660755574919706605919426,207399332809098958064445374711187398090197566486305739784935162392628033965454950104505545,207399332809098958064445374711187398090197566307899778196690177260342287784268058056662224,231612119507556352579486889190645259797620903912321551824183764218664925404371,152372072667166681475354252415759170083832819522776,51428221664692303143384495150959181758352667271793637586246887,20528136030194249816311767181335784,231612119925435525920321806009080298318499892952380629634300977756137583942892,85080409585215458709097398054878616813,11419293827322497452717659432482458985823083765,844453768268835384531267067855486554334128252797180295891272060210995322785359481448325475305343464709377,5709682301696517112872505862614483629014392067,10385851610443909113157687534591236,3451289534463080118840915107552190123243123661963533721630124734291206,28272963858085391347692539804605729906252483962518107459326678716370001213,9367190493453606120173302559610996024741814216595895885126,250574569120852827920244618307797163354,41524357311825489900474599822693757531783560913106310564621266182116908420,41524195524162267207318843760649779049424854874088878193677601252135837071,28272963858085391347692539804605729911569639582163440479702278562681069036,152372072667166681475354258460388250135982307712494,2515719046891646965199987908079,7009776224233927374867199923111033177628636735151064294437963861754337712406688510776462556477261352790466047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 124022995149531780300424431151302027718384203023663807451759829861726755768109695088186624211568271904068110030016104292585467491923055553562504631948159645328579982500299020750163743328037110994797990934129866639853124130603641059315595952690236931564635894826076563079522999194994093949640372907885202796789758875119087936512461840134399495368666482342157415526740617163294561885789086273571596456322266793075525963147334393735285254972846067773614194591923217665156159076770751233717874871056379820408273027087019546893990130270591244989903449723875963972433908558547395167578096466575886922551300308237881727248225601427987903733228683928961701364250358174347422392799184054978162587034774301321186716660845467365781137306311572467834766630706763835198513028450680643717371273779863034564267247910630524474122676662316298289841864304838597267568707015939782189449469714167457790992861876020814333141944641940100417951450138659543606122369220154468197364779159157103787424041610051239673856668015686877262799378964447706521406733323428191731627030015282315485198488989457518093860172993174134734240122321439076295049058518950834595232881703008399094775809082186683445501797926590886656287649766123780497549261083728030568744633089657079385773082235921710227491986866005797543276337950397837428256297944351689843197243338134652938408948480201536741877904488258718954693767414637970991441618118790928053476075653475232656691899632946694557350977493938480370173187415452281539676370734039418259612556763170601652276635316817294548098746199756195312463301125206659244222815751230042851456060863785603368408043893267930901376121141740905015447359793177951581486429420714253938757512956181813117085529481278351040997067472449870083230579198846215175557944679406534497199624375497592226063646132852931400270900708559914168618217861543084094574319042006048608799292710265376260377001276735166386877450991603661052279951287230332485914593947437428692620066603181168263684922606383800604942253170526793057519489579968022026144458719890838119994619361275136623156725548507867893768062904231572636360841445195483127216134417211209304248412109202269034591831108702503682341336967385458370178656897676512756015319178710470777633271939818999166027808972943194123944813312913516725004200641548203438690127170744723245545151497894238802296252911003911287396303152945234133740991749702868493769075545058901146401209545248659678108750860778860617813920426122390266266341278273442129640412030793635738740802748203852274419486206178798247368712930248529797084795602967225784287391338043785636666758347506429550591121766290561932640183975244459490111247322835660351802303533436541281146312172802507938781030780324232593693201680007917070528802565834971797066661917051081963195214018132353375267791117208224365483049249187624419073730878526084427480665037778277632956725216272718958943058295879773855658031354873352)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1043088254380183683504582661137900982318817643960035800049786571308549443152040330961485372932,37487819466750417215080,51428221664692303143406279204292750193876570653042543540182727,3793184903303541761490500853448,51428221679673792167351407833109668407813634760931054353522380,33508264066378416721555283977838316,3723877189608089100496201883373,340167535098474409448087449026915364873376662596008436418618633773228407693039,1043088254380183683504582661136254272484394472400519141283666717183939127727633007771203608330,1154341480712467327420636922264685466361669,2786652447526702429665423716022112049704918168107539216711874182896709455096192848,421299991877159347350784239241566209667468656081447698163792486399]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10254405157603228455110260520981261483576316044127042630579940621739167075530262060792530616076571598858018760670647791654043942699359460822086891677882419750535981631223690871706267549437948392051897754768302859597000557181619797046074627356875264564571677778097053198529850682672249160055982334127252326733175356503027071459146424885668231957414512202431802234782261842166403919465607487218650076198669034016370563361751225104749809288514089110812607242730017301767954478738838202070661724028655105254496287468678533246658038945428420164778556226517095465111124764023220229872122547400020884022925406877108383814541941964736638586569707064777147921818359816405458994821047584031269994867930095290972084237731372900393419040333819997963911732000163339786182539403481736112804070662481865856350994449150535184887369173746675590426299802461700480241082129022608796123606985155500484163587366156915757466608095219934112514391693472031541422277477498415075778683977754618364562789172040929344662631453987261711327217168882651474460931645668123100882341680312623697098820999105452806433945350328243844004925824334385164102290129341960556656916985769804509695819689546986275750165390846377907272342299718129476697465754189745620153541563732959214064587134361701813392246981680037600669194573411018377962972088016569867487163911013354667664357538095090844083665568626830536993983729230684381698608983030533150306840771821264927502562595517931423692914175432240422308147838670832628912722165297345047549592122121827321366275738700943331539910234540011040683034642600424428377623558037606151247423055437093202745109085234733937727211530625389905667630107413652239617289864415223845265808002577922683817075298101930207441847555412505495141913390427721389676718856544179860843574130553591637958956895468684458750619406451894782013528934768174142629771975504579408545041788279431300063843077669970144021892023127379557139131100498787202676363552341436199546918819078016070788062905031637734004766041743388353016385771363962586925332746680322517508703445453095156195694531017140193700104486262888626365834741125992496818772722434931688942767024318328016836568245926071763903862201112665830429480209391027094961111554309819500710496291494491753483371820180854283979191938947848810908850978274599820739497549020366980568784743822110480703752028720441568115508952548880676712854903741336990603106193831501828267146407538263628384755207917145037623088676951204714872435576326966048044520820387193294085636310426103598381679413125002157651929901626022026290551166089181095528990360079887866370904940187417339469920947204058236793538872067729734374342125426517308432405641204725658860950685946970488176893828868143309709109561178878733170553581083962876089278880895070960281848530068)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2047290263720858112523056509170258721644545,2047290263720858112523056455091878822060035,6277859089928259661060336816930267357650372087684636483711,250573595307643504070712359268052148353,1911606726310214734813867057282,51428221664703630004113934722956530197514148063646387396812991,28272963858085391347680563894635597970837394757869468166862786446753145122,83315049704144547307490180097644654030358821380389,10304662521891426120983331533136166,231612120114155152992135330533120158018743223934797545997662348289579169489234,30993245277947740980926585041199443,127330109177268516052805500626984164121630184619203996738728847308865348851763144512708948,17038923685119132199230273479725219467177664854,2052732125569787858471775054518330948723036,15543226217928285650977233963254902846878684645898925383145611243757977154756242776413,51428221664692303143411723722325784115918933519169774914249055,421299991975367769473357284460164501506691051845331100562389082497,15543226256831166183344872212253638070344800026702897514078141700122482006836282532289,231612119979426176954948695047653463898103350858042222784675233346127165530618,53513891860048908392451706210952624019863979151881488635598050655655470551781817972668224621699996927177467765247]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9971004935266633145630187511202849689923739970831798912448557227139273937912132077265541165084462508415624884559041565568567574971575382688726615845157504844124827002821675231115924493973199004403282343750425719659618350751049485815122364158226675973083583569227117108106060327087350088690381854426304803111552495272257225660532622124542182093390635612532634655103991634043843315834921124158667186834596124709932715551568914952759643864612492984847977739875981391251102521134107332575746879322303960400611450580893570305801993097961305109344120382366778433362031132945075119094653496784078596446999667988448493222115651700183493650128859928757709584847794291910897832838075670410135709058671571933276842463052525706638345600551127229778981725822877733959733980649850327355388294927099442449859223938976233579249682432551795890072419256607613913288925399903541823304379486550511681010709855543027677718711005936628140127113177352822136739653254979364579681586686342825044386403297837733798090069735356557386897039303577210428430016700289871603312903102690829189427124744909850551955354807956417967614968417589320228327510463970046184959553196268008274087088925771506141614511943538434417729241738621497953032638940316584148107455227790383647491618637573770865518732320390844725404682442682080636161492442124855163825687901443361741895227518147665372615084741344350166656044188126601106346681134055586033893486109086079060219008450693575376739219673042591868171757441565111028786356096238149234819021098590612934072582080887615360293091979499338762624724735691647983195232281340227095288354710733645352740872511871031398128060639634613757806987464627239965671258094921305540442376082483977774638368191185236977345308486154945689312838000679412945638297815542767842605955176505326118478843523505697422648555757342787457945006947413048530397575633755351339188519650618774647202722518799717371321022030150916422511841887170714194560816209328209861525113220237865200707519346916371757713430886488536624833377761022369832860078541557130730769760202577681203179852694451056408883686370172638409209796807882593179750115911386112663119355364872836947240891325748166075525486328956570300117556928034550619012074989629338089269139748465000538231315396375993966902446657366908403522073673550013532817901678131268764528394214097682156652811949771190250184628086870448205743386812992445407073168978955850065203199232246733706690288037332416935729564042704492754241469357112543954040310653817703893964667309344876066528509585896699251903647602047184646746098331219809244630682262342804345292470002265327777502378812500959395490428268102925408839932743230215418432686484918709942923109482781327657554636382337176108661763069927977763486400369784422732078183428215985873116628873922135683710778910987601309229262855780)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6277859089928259661057678198679420696691201081986065507093,1709784646780773366659653855012436197450518,231612230582587638510166376697036271331146338926092834711018902551311787893528,85080896283817785163665322033730822937,1822460534305670535827316450074,642511599809138600658772494793726065517339,31732093114755835896604,411052931922660649335399197,28272963787327690899432553056808973129833792954715175055983199425145217823,4040782583748739252703300100897,10385792160306032874743317551555363,28558900518836120564490359022723877,64474454409112587928980013229250781995,2535607091896906265157354627884,3070215825937757376390993781554,513810151120622790387409715,309522645611279106643567425,1897368297558416874058728250364753197581609781282496105277984682581812682255901507,31436620943808122168133,30587141479201287606885084151325511,1822452069906183584194627412808,631603954388920033909855359428586725712713,28558900509164714169720502517015371,64487273602649852726073436005268027644545652209066209058977952708941694349293105342906909407701388087257242739533,2248670961509874850176664857702510758208344,128285755708496281140666966758405186394,231612119345788443848151474641379107906842956259168702571814151534538242794336,374793864665728548914570082,1260185640645902907242815131148271986925610843676156772,2535609509748077058486101320549,170156843342757864317715626611599745895,28485213949601381163881,10347230293496288395284390971919894434744267710655698370383443871425124910187667454987896057111402,231612341010571975300265982613144080734018781075607325221309402291508415439723,2248670961509706490331322045985120718824305,6277859078601621971743180582600863243140007679652588299122,6277859091755136707721306846434026737586554856555981185907,6277859087370631795728598091822972239437705797588183556980,6277859089562884251724952469128499488512130327072082371445,308307963849053923833488247,461828407164722774384026488,309513495017302269079626617,454574852247034997724980090,3644649025912980940604503008123,1257893374253856096694876152700,231612119345788443848151474643206341808991886862330207525625729404625622279037,9817528122355640828064945041875838,10385792168770284481455795869623167,33507134947786305012361049418703744,231612119345788443848151474641379107890509402646963656325572170393209752822657,71786750255154611560057517348058440578,14006555869630926306198934329489078019416695683,25317301368298212654351242030174242929835703256101752559524458771572111315292016288644,15166183718956130856362584737223061293096379269,25317301368298212654351242030174242929835881662063340804509591057318292502184064131974,26861305925578472137608,421299991435800631581452849529412355335603023680529672250913596298,1257883704913064277951489745803,4090226434055945436083524838285,9817646992405739255553899744895887,2794063141237310951623768877764265412400916523265636388488593614257010266888938385,1897366481680698932004056880280139507452526107413144851365001999899526189598057362,2079974654236152579445479666349595849335701,307094018911567440793740182,16414589965081369061173678115451900986759259034,31288488529444641350562,29856974740725743986920746115441572,15543226217928285650977233963107759325327202436264102040632362449096878029433563456421,28272963787328092781102107325993976995223152331016424487440412617150440358,1911606726310160691618338612136,421300394028640911568620444949369154014122843948653080148931126187,3451289533056224596615307851011441994587011651964136429609485065397165,696982703330828668123036808334367241249711,1938474340153056685617284850987632383632305,1241498960720602814868466069591742844019641,16771554335426099250880199640420209795765380026,309522350535431527503635388,2052753399140817887792079215702134669976512,760344773438085610376675801530523710568896122871096263,4697654129891794420911098719113147631573487819133942128890102591744394805933403296846082825617763284124738558,947449799596226446956721876149376759243775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 252852626327418026174917220504094223717822212430115832257835257944414260826890731977443685503944079712419812904418306525980424232367014326386972610535268261299217728322174264308565461966955852650382159774747087763501669186900505138934427800013328559353504598741869175567640866605095871843406644060725456615988969529739745962531041250958274227190854132235332737733302850993894342606058543791414910555059479828368921979246283837193421880533292294888018653303585630786543441626513918851726030306083044004535153579180697579306357914657331234271979116582916698378425770207187796209721546096600836216354102350171257028583901095713608861511685609520061290071266122543534797459000771960315382588457889084450515970546465256603236265806725321966120255475979877851606587461870826203874666226183243360748419399130652062478594811100243465335268166895344106345532769530039785182969215285107076106480005651809436430900318589963531320539333696886653112490185753889760904604257509692926542239136913242826728492695363806080703473005940836216550621861754094431952221664304620125540895424332783079778094017957556460173422691622437541352860547207743986286153149734149305753323848670294145819961324251044801235951045616745091666596797695841489711516390279837338273653968757571449973398108106512963609367165669811615094322880542355204563649275739317688236294808855618487800935215902557146288076910829836906838178574434090093820947064540018138379984930613144545675665570865525283055142504168868404815146355545313178775544887518264671859021392440393082734867001687557675843773689746930083671631796667650269818296741803567907064471397507218541795187991953723663986233417054641763701591812056924686447023129693159945647385713969506355595893402877396420677134023499757698510841753312308922430657005641296099073251523382793299216564680207099500819587326056592895765932345417611147548226235030079581985349602524239565609345503778603695911774880182681487644183051607170995420844351690279751539516865334004116638812335583570727537290093297334428146170273489198844516508037025480551781566305604482187481462193361414613145689959334355396633855162042044789904827943588380885565723144604519775258572073773276282337713005286639436388294346566885171132140126931170594766920878521717776167006780949038658119764320255492840996712429602628935136696209940035515654812469983545558534621226504366914424002347594644497040039278174125948972667511558570071849391870914463094001288237210576161750270699730522245904508748299512870781333557026888007694222126364766357382481296365286519598354421119425969817105603781442939133553849594030210836360396194563038514869962471098561207309554830481624145892498564216774797343661032274766414781123984900508336240278177571116748549235736387007142223820337156133490764104985683280863858141019519347585167762823014891901674613957717028776557314267108331069536635244437055235186757858922701380874711220299106579087540707819786424104830887023343860826620184419237082937835404555305663223691497815721471869579819320583015974031999598926731204664014295793319204554095300402504707961081729714442837121885696370962704700943039513550074965881187723157280954388441)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [85080409377227024261376313574648882340,309522350427358332196889766,76738893174419773801364311605235901521836836827406779788043436,22717259503954093552173531802117298,127330109177268516052805500626984164115643874403438251286056271789184055332413408186410181,28272990846017086436237094150679225434399857803145759818086988159810675910,1897366481680698932004056880262177652017546111659543115553153654471573463340623208,6277859074216894019630049501405420906689465830948147176819,3723878398533872721526152504693,1911609144309572031849968477558,51428221667694593595555248490501929321771063516566297771386231,220049884628162604697003385,336095397918854265183118715,3367308141019678094922330580348,224887063646008479695152510,224887063087562125901211007,1802636564730466494972551669120,210378477620868030871774593,28559841361732000181847616044049794,2109692848188682590625582425476,307094019379952814336550278,3783299521305122776650426033547,2535534551182082530045391054220,270826244233001597423756685,127330170330363684455471603484853289944948642635931378533068373818353237933226591140586900,309522350157131355680286101,696978714916545803743623462352656141952407,6277859074216894019630049176787828413177217202940619924889,421299990822787447265275646010378911918766409859371995166138705306,188614861280543360269821339,220049884069575512340964764,3451292827882086873221889653075588623609405202597248382706826155009441,3451289535065510210019595242256788424515250329770668304260318054720940,27451890065298370504109,309522350535479910310225326,270822407454404444525831599,577740738759210812852592736577330068018700266103186873,28272990846016483809989479394974737767633548717760333663134944932367050171,51428270755444944093279454239770597276118659618595488235136445,421299991705519846773849288600481107555877611055372659510687966661,275668147256834132020078022,18821502259923732207848214627099691919766487782482543132886754178752555196074160858575,3451289536271081622973822252983581740457406477033485394606907710645716,309522645467177119419147733,1350402616338675437877422097699664854394329,469073844055673703655155162,788460149714390279267331010841275447300194108114061526486741908398240630236222256840287197633177989555679,22717170333585490824870647099401697,1822467786679834455706182002150,11285511091658250880896804290531520793415296491,309513494981273472060663278,318456518393465554500349172582311760155629001341451965687275866863864954988031]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2445099238887714134339445188412565630076034852408899151612396391943076071823843084225854801822986063802266545112798589250972665135441698259468647997100357294518075218738045107007486522617146268639083727296057023508480606225630451200771640325229042463346712958405601307234669361410426980825737453299569065625217784157768778459017585803571009606310170556756751010873764253488030631869146770603280430814270664713219091052030307887042614750080191716913717945038535269820216870869396751816659267950613950719222156751299915727540446163027001144105216805433007586907000900318596808925028770700302536144300813677228587728456268721952832358130641037795431862063961966672854429718741597401420499928647247546037322706251231440934437420090322920966831742673156464083485444652281581620443375935383527938623599946660428584859726286726871333123483404486803238997740375511831656288191092098802261868643121001123286796263732148242769597028949214549558782744415389365360112763227692226948942396801521882027715268981910007122215381018760067010451812738792338709400280610328370445465293456640335177859168287939445151138017950835453414206582581307952931046269774909472620819316616232705422987584353998296621368505435381767732959664380922133159366195481936321969755878280844455748016449507136730915574327869420131642355730706582223915297658737760364337288095912380803821014858073228597900021735150039437524277877680668314575158219226802907590315731341145559233462745951321584137452637840068838764644509421579196642761566773990786243744388333815163101149538884958972632495082002172760343477605554636124694162705009965886129437515360524768560014175080188492141807257589384206556490543000473662617894809369867337731544800463772695142406552020977021369541890973095987318545364763830737175700789712444150242801058597593230829914734035271506910733712121066944003787944915721101609706185658538130787907309955587597462299754285103140464514909781215946372300949729071969841239591611229597141271890660630296295698151153893841799458786372911723009025625639928348549309599898609327410720561068172349191453272834431947176625302572824277535462685439298704561162290495510264361158779447585404330107762571675516457955330737557645726976591930072514150320767980813257606954631233645711355019002923614349999848788777829806963628134341186422333517756805208322878450077801671977633886170147126878728623441178860600322574729628911634429474235906871091742614210393205634847220087902834089515494484128519477322471683387982430745702205623710816015695074095126061988863202470786275574316294874723622532819310099567488227162047728534048740910360985118123043705418203478220491600843239534158637603649677739980859000384128896748223120477015997318831787664321451443864872877305108724994396752798636294178980992034882433373422067827391648287946078528085275822165848227934411923080191241044348613227612586181499726480600421582969500524127434284239701859375994901987573155587317183260174406918582057588333847470030405837849488812266317549117)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [421299990822787443611521503659196612124593222888412468540364269066,231612119345788443848225073351150186343394966206746284461264960922538950436451,3723878399419406447471489754724,51428270755454444344565722730380333033502324922258165851367014,80425433767252653926292993715573761663,28272963881131294045084589273163829133924498408913583446666151498865845975,51428221706616208584091128910033653993811022226300809449449177,51428270755454080485607063505138902963999164630492771230557915,6277865082451775402011651723131019461187862286460972836817,51428221667694593104911627544979241569252676567769740580628434,1257893368645937763517066946518,80427868191254431186042182980697106393,6277859085909130158397694524542550287409949568230114076646,103082735384395234047941042311421394675465962756371825597325265423724018691296410139242813637209040895]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2445113673605936791463000622914958100806477854174929923348261276354934185950077021198448853310033897361103298677499890176100088735011940613839973387383636411052126391576842937914314947211784696420344669650270753541110558059715883165817909944876321247163292708180306060863148000892503721029979302761561550047034414879883929872141893463693617617229768302273708844920813145782944913372464899589491621465154817117947570567789081415973322420501962511591384693940395697170242588592288863452609708013415272047044866791138730746475593595498397522774646370215026382509925523617383521389715576178720049945200654406906798975611067524667866854377798582631321395258515411314845822786286145515006581468530801277616781331097390711715951611116057251088980347062115582196510139845327392130560911824408858502777650255416351969618692942218309815458582179608946664074302681644847872968756839103225551768422038790371175436765386428676919922939434465986617051767926601708126160849129565244303494781856266013677367079738045972877761771908792237468033785768887324214316720413202031547712774212397929717938944161527320697071395931417114192673085162910152084562207958809899901521097988181288063196323239776361402058587798232698525772532064992501032915937175062504217738754838677011559638674533949570988359919959450531906322545416545930467474112182415762136000260450916343768512276200977360017981907927428127149843714431725231754484748653924712579399949048896754199433207115843695295505328600388333181996645003887016575986878862162202721817987149270376288128796390140810984294149492216125463036967130346737397877902159532703795143889448330813133981439891623730003666039840184222910046170894806336727224987815905548820244149773845029869405945438860796574743024834002664849650234834503489264770933713914118582397037315376010239979942528311036749536087154107970431763500432305353847628541505930774648490763234690485779642747138492896285960665275425879650143122570707183198392786015829173350745660266134351754368078404057108319872532919986764276539632326425678910688399785024566256501260107282089009486748805255589293373395195085542910831020857064059513819483202254874398677086506676748606303068487547253312793031624504849730751626312835881095279784947809951701020312835678036264494856249044090555449865606431773340484793515823353844992780998230340537947669299764930571709905934439101914119273650864248870448626414029250506043455414395873883439036582587599695879723774963463140249039926108356340711416978460652170407473170239648469755772347902631188707509613664172715237393866188443283601341527865742582873348376360992263192585172356008236324716590540216295849528814258769245311950927964383734047802424274195803768199237169043359557896048796359759785947166052953495508043967190210613007167846097470481262973345534398418404101230862306773275695432664846324367840119997922662699803425734353099657573975984)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [275660471771971613638404108,6277859085909130158397695173609383886407139735733058021533,4192877697313369798442044583406053809145456802,305890997725597805096970403,10385792145795528748373012304930980,421299990822787449092732610061126719172121664224319268161068116294,128620753207340805412839218417745091397708449589597,3451291182376990038754386353810208738243716642277686491839077230586365,285129709758405690748637458215123593727]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 5544393837604121113734299289936843668594796397256709422061776502685033681575573906236045100337197104472753893505842464141369679523370179230588054584393342067099056052384710626142547724899725181792705062004069090756419932364866136339874961351074272021784925620623738555872926655849111581234689041594665018709921641895001591582783122375301336467108155426072574794583200363613487362942043099038224716071806675521657929446913513381321325426586337664080779786654541336785209687641865380170371176132155335947503913982657887923915352737957942848098343352613890244242513810893773169454901891492535516187451453713747090870494174975865990181442908527193272277576276133794393706184258200678461805213608272550156992607729111038931051199689646274653213786603321278737366116173785183519753386171782629250346537299789232733959916267388887507740572175037530630019171499446935943748488996783483139089451657714223352222993926291710035754451195720955619514387564503524932705107665419286239474076354187402631396115449657071593238840300267128532620875984864609496362840557323022134416154183994224129742397262129988692698160268698306457277786632969820885596645806789276001815341998748374471750378368170301797314539782872591230129850136162424947428208314026889884645721041371971461130332129386967211079719453445062367126544361694291359155707841206599502466853487562626803938550194092955261338436420580410524256772953908586158507875076953771687273162355989480225805618358416887031914036605335393569611537595957882763094671772550742156648029571923362675074485723690832873958107666710363244328291460284826040828131262363971470071349731886170653929512472854033104222003021591759885305079517015822078093937807153491329786938065332260987488653230580503232767169498697982934837857119019097660618803509559404633226548471924780460130521410236353782398793782418926024836196200952729632886261191378133134501819150745308882250109442917364291032073478170758539381584481844432377213515442627490746114419308963392299505175782480742799721307446851131241045803188592081896291166525664644101168134844891844923527854946395897902304518978501483783233311177698142954038326874432859596611891031011246208879497781629848263402794286426114699661324596932873596521145055637526295818813679621506265527482638626611376356271956563780531204230597547108465839972150348208376122856491208542699068733218622957780218254150466522365166948042387001516733015451750180653918814466667983273192000612254174891665353734034746774403701474420718312045372090905698031943100765636483579197052077422272651177981588509327527828501110008926224199150041442208733774352558622649152376737372895951977040817513716490977560229925507044307958058328909605525399785149262694624844066349571832432158534104033696684806848926405)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277859074216894046853968651013474452080155375962246490741,2535609505025620501427032959606,22717259503954093588206726867987063,6277859074216894019630049420275782492082784135159142034429,6277859074216894019630049420275778861320828571350354766847]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20674632028643090313852616181435872327308961278136311840191230064709802846586268363778671203836706196296256029102637374491461298788753457788379781236975509220865088451246629108948962588733080831155654350182618760913584116705467694766207854925621224651704629460185579862574246771852193153372045646348591300260363319192054611710120144832886300322465981611709922707511417924391554755221973009020849990797138452043348961081961118235617395566235100619135776943427505965610554144906273718995070219956354761463130200687621064201905614634287593686730647496302727796700944024812046218475119798305124021195427104275382183319199317237811929500453899992904032088170335288723247949567969141384764231138142656197300575107107571068706830630166373535160919598652801171095148831444968986387099902084989639488453180559960703892571496331036511710602621784288973678404292652918540889645266855679544430800333594952429068651767878799625859826388444286362346754685328449698695214143888881688724124752859630908465593991808138280910258662701064878403069628607031963489998769511780650208157822338815727403437095631137068595206476613312467496844823787265742961504862708780528576007165593923889715893546975933734988118870861167107562298207315080239200459515412182558307909896348108104018544755684395449403040419907196387126455481180628441402790694568043852467776789846076805347362339113611490746757724884158076856992197751740888158658200807050302300816320065903887626849469587970071645661427284959408238113478105175427882362060515941509582858314193434858435608762911417280245765777697126180887439778197912693836850594113180381145213230443203662865942157805252851576077019537650069253577574138959733289384946725147945580730825368655379303849524846394815922585091070956256399933218297608520554609502224926317158305341153378237989629063976815018023088536212012982628317484140844005925593047649027271521419989188974569287190787469154066953523711187886071789691140518708590557765494191794834496250052309078173392688986088263151635231602461855980458550530067924800335539385531364689278078977943558528720589363134360351825556297788913017350317258593759198883958529532512983069251212738918614767567254013782993544878901218822720799460218083731622882402826197171394188262681410370936653611428123628330147504567518183747311982799906909972600071116303919821841188909603077882854592341614777636215929702908875379960579343770422682575570435034018265516215448788640487286481705246891318488852835944573024516018004971309678173166630678990470799891094524712933139983141339187173830350582556679156723417243414677439312439405590041626732794421383184220054687449912152401293384884442362304485211818552290966671708644100872693331510241045752726062780773181546380574847369332324089764826101339356298409898704445977548590234539595779623504953996918768816752557)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [34156647478486546852604745595628613,766340220626297826627026134250896293576621832378133578,3451289524820274773988199481881460626309164178504343358396869985578059,766340219020616945755621237400857960592922020769311820,6277859085909130158397695173579657608985913761187178622107,766340219020616945755621237400857960592922020769311933,3723878398533530386368936193214,766340220938508259406454858232396349393698893461859620,766340219020616945755621237397226017901613510401862949,421299991852639419427770066382650011048269033147164524211544141140,421299990822787447265766338637303238068373381830668917824223063381,6277859074216894019630049825983407776260087013591072779606,6277859074216894019630049825983407776260087013591072779607,421300394028509199213919495700609775850233837686338110770325630296,766340219555862057097556223457181816489500480091073881,766340219020616945755621316641109733053405906060324186,51428221535984796031827711189345791449446282338632438398725467,766340221161515711391761089647753532120182508521663836,51428221535984795808809362856002392530961955192335825649413469,766340220893906769009393611949324912848402170449898846,6277859074216894019630049176847249536833947125545273011551,646734719248769959362711698107894750613027807876143510132552248674,640152701019485135194091821377665348593096864413609190679157812579,666480773936624431868571328298582956672820638263746468492735556964,653316737478054783531331574838124152632958751338677829585946684773,3451289533859423890549413737134904674891966992338001288656212117040486,421299991926199204658537284204083160595156919259658608751137926503,28272963861376400511380797334609139097380094406666416175260146039543704936,673062792165909256037191205028812358692751588809992663832516439402,6277859074216983255279280644211329732946013713770682396012,51428221610815506784845318546070844152340481106263418640674158,3723878398533818651929459993967,231612119345788443848421232780379592826008672918193040168268758270800482676080,187506403352707492378230102888476827553835305110076974503984546137955299512763888813714801,671417287608588049995036235846255008187768853682895450035440725363,1897366481680698932006266738936869624430663067822077371561802041994220287195590004,28272963787327690899465482517136180764893961527676522874699069856776596853,169105443605545386618480959707044456470118427441355785970970619632373071308646019542166903,341072160795570184524385882265918239812521570376526138898030760995906510433657,231612119345788443848421232780379592826008674053988160051358637524821085564282,696982702843813119293798148591810379394429,231612119345788443848421232780379592826008674054176337818400441798192788483455,2535609513880724259922824277409,6277859074216894046853968651043185013023004502559825472933,6277859081159249837072260689417681897935483285476002377200,231612119345788443848421232780379592826008671376640767726990676407583644986865,51428246235504598002918949536989092552401079781129486654123506,270826244899602522196094451,51428221646741044442736131763970694920073975295924416110013940,51428221646741044442736131763970694920071909260588160640232949,51428221646741044442736131763970694928537784198800127420673526,51428221646741044442736131763970694920073385000114057404362231,421299991730102636074894391410447932785252050253310889919012154872,34683500108955326230009,34683752310534458977786,34093276356190658506235,30256281531265033842172,34093528557769791254013,32322316867520503623166,421299990822787449092732610060462105174229206287867369031927279103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7272800291837660965900652922767840478517949063266100332886995433459494045230996314153367469780572238174161506004972038722417750079014766874203854972884595972727682926757118718936598564827111368614066883692565763414979476496066515886836421744247450302348824931497034236288465868512488099256637855836150619523957956020254662169375990504198395674110763269256443287090240381818305135657716167900611604985661353968036585303673151661795934280795587116215334675207385956742458150001952566034096129533656209732550472838559993573389422998435406489887850817212559629900026179850358730894789787121462817090184837214948321357586918143570990716308062999293575310571394023093539498395368453663851539639681374214581575310830555867161026318520039858636518128099660781599402137648360933611082670150456198661747647953172648706446436007445729888109096211829678355512346390613907014943917493746435714150290813652115332188856093870430930515088916703954243021472397686150081520552899851917272800958416536731721463873551535700692789742084375930196492300887894894898869235096374150876657994635717640884212116157002051327500663926435991790056316362162192503938252206024433668889170352247523053163324731506622894987422152465005182242944002900995509722354424885904006434581579508899715951758817989975598351698190845619853540843461345525419509445895705519595653112198651825603992069473559897489002504544702796150722827225886918489563370255631871490676572825214698759857269574581434644599934193105037298702744082430722237143131544994315159766994900426497575397142839249195090480648254211885214605915336855240218099615465439115165542973216106723705165113637873105044986036664880000878127084501299422324714302818471021456413267373786163203314570097308990842904201973204619581256490116123029197654411116770669168789942536674534225294618588443941687391018568647734480414950445699542070230848335333287707393854001324068795115572643792731870934313704690343866328745632676043842999204235502915344105873599036198107659944542306065265778643490795666753609929261646098071948768012223005850034274319975436064945565519002314086964599713438534307685919506257667680914790984184561550210358943721453153521258189656155733546946404214363449636369209124817477510481677309333627828472154541234486893414820638832306602646330500689725922875415711992664309929979828994693957534502059267352967911526258783026774203149390872018212203156432100190706322814109309386298032330751675384409136734235516128169283306756687421100250658264313240318104002519699367919122766367098229594506829004111974092353774459974333297803467084811450202379186548785426359271222045494129944895063452773978296274006458002812209421471844864993191487698481775965997584568332892839374766744063795033996157164175294143963081231798752917047089046493608502107330536345556529036989092697456936876637192583379582573327347199827038513948574329993579423870721097950219739983029625192033086810016921104470052898743875799656126747231510881538006716459825051067802215076128741764219574552968024427561081880744816356700194598305451362415176000877040638851313756610251854574471795699836583530465982)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309522645737445873887751680,37783489987423336541697,3644649025913052998198540938754,9817854989305323973027599137680899,84415876746694950045612314105944190468,4248752881947676631532667874834,1257849847316485728441354595861,51428221535984795808809362856489279306217533920095307000327879,70524992486200782791893515200403143206188139228872,309521760131561158234910410,44215688136759866504015519852659247856565772496588,51428221646741044442736131763970803874514796229952093591842513,76562320346385299817772857442595398973579772456624601265484114236799688416661697055622026306013769428,3723869935610197326985517903573,51428246235504598002918949536989092552401079781129486654123736,15543226217928285650995337125370835963335991769909420252785853256992117139896224886494,51428221535984796031827711188940123434615256543505608628121314,3451289536069871019590412538343120146485950770955283021565826765827811,27452034149688306282214,51428221535984796031827711188858865045597023836788249940733807,51428221700610167382428769921030925491871475069903784509190103,421299991828209296761864801156156559705603881118513719260701143000,766340220135681432259352425137110491578357879246565340,421300193161253666839912034607014646446761173737597232713594318836,421300394028676829432859489216163695523828928481829812258819420155,127330231038771997025101128501268563133087523288298052827469055737670515201595271231057919]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 525507156115749528413577598359856882519298916056370985461020387979780561039741433408262612795198774305379744767967792924835281763764238211345898622581153150820257991012168970870253829289848784838418998782046738279242290359110136090300803090812759585449525606680014970594241025284076924712275153196036790596142569314953072129287917944371935462641496294548888709551026077188700795758575915647724257621843339003074480365325735612229695202595571727823333429034177046621976933414262671307982075029548762970181837048677050783105252643580048702958608237967653393599568591645170656382048153782710480308627099487894088624918649372629054357950224748685367334733855000069489483508736969247690625707102660245390171693157103355423150621647161049710878677870705832075303346189911075566000249496753406651643020273659986201816176221902383369578339952584823619721606398475059324456021776512281226494346763577464271130037497958649651866741182790542577437393957731656553599871570493738543704339850001234672553829975954326222385243583043840952981396887922933943924465911746099743635595430592535858805373768347392455467258973732837590970301779522597346754472807325483656254339021166485656566748502873921643531340589398225584311022872884482491277237586149174235151253660629576446785477804832988757299820295505698541985049706311385406181404166198679843735161920737208055417305422629939725522807819922388414859946083919442652011157122066940334169527608007213044806208887259819729866293291843982297928348683957928711354235488532977529834103756336365292132636923817779543852017606312402443439767379060917382456021693845321135761127837044994020062210959555618328348499147363675837942560745001184181078028064529834167682053732657938128729947480114598496504318777272345056785204029032924447045543454923173369569531587585117530493964977722445026731023138461301537840582454039180181541492192265096822201779515345961813752308045711082487691331405095803672553985859618752706014240722702689810702946434123193748765138793177989185283293179054282886562463360399711551825940551533107076584121899960638134743097507713093578568942831432104177450538168710383384533140146788472108850111497479654554676750899144091334559919967147179214371599487214590764029308669794302477577875739776103201340348625045360208821367346683000531287374195192715813998226860102365506687696341167147011437430737008559885910339043365018960803458287289869041715723171024061166351764149968042593028141181087866384692731672162020994021808289087106839294767836871761856281892995811291496159672280499886292551971532465728851784702393124157011514090198423180830651603439598349738440138001154004381499435585490585466136593649041342258836255710148281329418732995148138593098185062562075233085544057244610021422858753253116872529557261725539548316627791318246610540518201141356636008546691969950158228659225327017181424670983894818543969312924388539212981222088310671014)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766340219912673980274046193721753308851874264186761248,6277859074216894019630049176758113016531089609027832524842,3793201830627298631186435846340,28272963787327690899465482517136180764893961636632174687650200000821539013,15543226267687116261109459526694068096808715046866545102976802982898702534495512899792,6277859074216894019630049176758075538649855747625382195501,28272963838340742853232423495348619453265684172815504829258593261537603888,6277859074216894019630049582535055692600227299183834837316,6277859074216894019630049176758103348371303896099203723592,421299991582920203504355161583480082956104389406736551536273797449,51428221535984795987226220791797618732302441801147790210249034,4179213033399171955622114695688769160506412407097023647196469298770251,28272963838339336659838067299058310148342976390620682118026066208959770957,6277859094678139982383112682801766605283611879122773881256,6277859093947389174610685217193540150182997495353076756905,2070078766931784644199443640746,51428221535985892202684423682582989727447140937422182173520300,51428221535985892202657199763595670673381164656541635410538925,51428221535984795808809362856002154812614158084349906145128881,51428221535984795808809362856002214243414829181269206254367155,51428221535984795808809362856002154812612977456680594599293364,51428221535984795808809362856002154812614158156411899840180661,51428221535984795808809362856002154812613567752490954378817974,51428221535984795808809362856002214243414829793846716506976695,516739859220394682032469132685864060778822476638053284303216751032,51428221535984795808809362856002154812612682146621640479125945,22888965253016051315701916856503518988505286268319943176755926042230871522554185658813,510157840991109857863849255955634658699460731914198297184702345662,28272963787327690899465482517136213437318909445107648562022878153132093889,628634169118236692899007037099763895117648515501821262155088277954,34236113169606016660444390234427876344348527161082163358778589525282959811,3451289524820274768001157533830104843974186600671473882429070840213956,3451289524820274768001157533830100191027005775316926973544904671539653,373638685893565364487265221799611713863581325126988158551565845420095394492870,421299990822787447265766300516370139082054285670543783278708437447,28272963787327690899465482517136180764892500916861103712291452468444410312,28272963787327690899465482517136218881836536513858470273462455131853074889,15543226217928285650995337125370856920539567868084777098175269941523261660730273444298,34677824935800612742840214609613605973305885418218346059729874875786899915,1897366481680698932006266738936869624564527422726284874554105093440680189707825612,421299990822787447265766300516370139082054280062625478684711891405,1897366481680698932006266738936869624564527430703681060512195629237169451621298638,28272963787327690899465482517136218881836536513850007497415062979667571151,4179213033399171955620653104788559124065982319468037519382152041050576,231612119965942912612307790557764165379715399115175858942185079485916977181137,3451289535467146659328659603013135615553827650490608029814920515563987,388112697048229888915211594925697702377912502052640318046981614228844900561365,84415795537821118631878829999964828124,1897366481680698932006266738936869624430695736924441750512308120518626346204574181,28272963787327690899465482517136180766888371121789490966970106970880193001,127330109177268516052953809961172807379013517866160647026335580697044596169892993891611132,231612120114242373572592733627925847397682695981741160751222926380339251524095]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12377621069895726107944328482944537583053898149179885624864052678980667352332679826158499187640449633646818852453898239165919395290720268916858272320448356859998038741922981294736756188778688309856186829011776528505347700586313290971980699745477926040266552274519031940622116292454116903504049758086825483519089504153902157124213692300845488162118073264969162349501746042244865264800969860543546506174808663757533077584633910410392897223870566775805689346568715945548554037713649854780184009485897781070097373761454262904799990446513588479744934912309549431468582681449503891843613981746063798674105987804384077963045574064632574089169334592960310660793950209557543569803957560586584780416712505606440557974101228714644452363479331517447183130361602055982951836684574408740434332021283884702311132457459595604286517556730616736036768324156839005282306067909551311398435365405183790802928702500272605205925048667999086622637836802595699479990002597238842978563672079671098064982432054873423247067606862348268418490326982941018390756523424156266014477865110975411268597814236343679361528719516836552584887888443267536676908208389965332533792297786856249329866500674544307809531357309094611534517665280253726078658358879597401934545430732086341480879592915455125956087849161208029863265424653921863312089477914312179872675028071780747354026631084040185660310028397279117789125943877247963193626505189161585632107545030858600694374728258393656597057394049065133505299069989736408752766037615142952506336153429646817282625178077256593513454663956383544421284578708453686076570744828700306283368712193633024533789556353375934553934452641203351690603596910327732889529078610301797294718424295990253615832222049977570678761530867806693257756222284412289143554821219612354881418905369807508025518610912550275231810949375368401698612287749725535584361951128899208976218913069539087742891823597594617268041611235057689267950484296276229495723945025554987389590289053280248045593345825262020463036879026384850536497212569234768218391853688824600697724684563470116578753885249476879397618749757020963301382044582738877738827338094660392665211658385155144914039500901014751883586707409776305821940653404982891837698743051517296182189773680136702022679935920528626792582513711273961206788659770494158015532414186491062362360711738897231163340649675378602110762324605272608411087488527896353098522345737049635580367326039707360763424804003584915059807495636311908192801469234506236900519198494132008895673960878408158679868529525503397510795715589175862862499783183263354865399784470493307783091019435149275802924588326437442787870350142554212049402902577178304688527649048004820948824804942970897508460200941940369274241689625410012024774535854436580266479339785663998488004591379683155196762434390556306026618632491678157422438987421856218453492763971791000207051461144954574628502839181544389525348047295080769323442014143274253525774858908316606318799087984901751811912667593102085181960889743728228388271471626415776934209071162959744744216397815275471794615551878062633409171473948139248883379991928658616821110484414795098526931674775109080234829840152404820422079856)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93547390017165154511184233080716066638365522801472]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 321 s17 12800 (Replay.Compact.unpack 321 12800 3068722809505673199072412055538826128601974224178208641096664442769570409073130521801735074889346192579021166496854114491682708785086642152658112848271519734384742315913124079343812797049448746787825167861625823514494688391422206995940359895727544305139941842030117847838675721062054018958146756869070748362742933018041471146473551465863937866679692045168849954553201488549061011592436803792921717985383340996028091469844243332812693629760111948713772991859705144889356084608967355330919981910487940277213510402775727471564849055139417675705565745509460416788029131150655108036306177056448345871400469245020267148712279188112245423750571335807415726886181390617252279904533996878252428814788835914703785842383909589753783086204661868143428456386401845212307317996056608563648990458063874495143521790346383419712569397993913672543430216548021872340606611293553265519919900686829528298086272008993334083583785592235954601962463771280234138787174247603066603642780141142176938967292878648391780447031178005423461135431163940861210014855033425868991578262732295713055381248125364838773270478966449921395263566901775732505440897436512724644012153201028278188247577385316036683112794972507357444739893336078557102846559794814517360915677450290081620067271169807973876867886010063853929945236038738600786515765907276109839161812654491363403772464134969457736719953972542092063841484463775170342297968137562383732613824345845343297954640329020967005047928404867742750792755343920838889106196528941168187665664283027805961649090139786578114917648866386804995453975616510580486939216598206636677087120295645635249874172693954083192502550453871942851805283729291579051891862587660758301911775537754982495530601369975723127065364095505529486353217162471880970078236585217747111876618028894656985486828451608220104577568300362655743261408221984769700)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 130266100391980719864471543690093437020389984562606849627701731261190877741056 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13120
  rw [show get s18 13120 = 130266100391980719864471543690093437020389984562606849627701731261190877741056 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have bit10 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (130266100391980719864471543690093437020389984562606849627701731261190877741056 : Nat).testBit i → i=44 ∨ i=53 ∨ i=113 ∨ i=121 ∨ i=156 ∨ i=169 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=253 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (130266100391980719864471543690093437020389984562606849627701731261190877741056 : Nat) < 2^k := lt_of_lt_of_le (show (130266100391980719864471543690093437020389984562606849627701731261190877741056 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (130266100391980719864471543690093437020389984562606849627701731261190877741056 : Nat).testBit i.val → i.val=44 ∨ i.val=53 ∨ i.val=113 ∨ i.val=121 ∨ i.val=156 ∨ i.val=169 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=253 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
