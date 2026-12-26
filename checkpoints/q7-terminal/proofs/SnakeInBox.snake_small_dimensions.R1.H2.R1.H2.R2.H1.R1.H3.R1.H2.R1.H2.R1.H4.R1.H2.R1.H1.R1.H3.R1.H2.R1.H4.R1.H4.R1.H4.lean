import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42334217805837)))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 1171471) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)))) (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 18143082815497) (.fork (leaf 44531361882121) (leaf 26940249612301)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44532435656717) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 97316511015049)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 45631141994499)))) (.fork (.fork (leaf 83023128322179) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 98416425328771) (leaf 7748434236364146507923)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547)))) (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 7822230218758660702340)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653)))) (.fork (.fork (leaf 48929945346069) (leaf 18143619751945)) (.fork (leaf 31338296188949) (.fork (leaf 48930482233365) (leaf 48932092846089)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 119307817394313))))) (.fork (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 32437673631771) (leaf 32437539397651)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 120407060603027) (.fork (leaf 8043618172539877081226) (leaf 1286173))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736280084) (leaf 103914654638235)))) (.fork (.fork (leaf 103914386186389) (leaf 121508719730843)) (.fork (leaf 103914654638229) (.fork (leaf 121508719763613) (leaf 103914386137229)))))) (.fork (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 8117288054694580748428) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 34636831121435) (.fork (leaf 52229017165851) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 52231030431767) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)))) (.fork (.fork (leaf 88521357582479) (leaf 122606352326807)) (.fork (leaf 87421577519247) (.fork (leaf 122608365592719) (leaf 7010483411371519295630)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 53328528793629)) (.fork (leaf 18144022437905) (.fork (leaf 53328528793625) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 87045020344130017658339344)) (.fork (leaf 87046201075363972919820312) (.fork (leaf 87046201075363972919820304) (leaf 87046201075363972785569808)))) (.fork (.fork (leaf 88521357631641) (leaf 106113677910173)) (.fork (leaf 123705863954589) (.fork (leaf 106113677910169) (leaf 123705863954585)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123705863938201)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 23641983311875) (leaf 54428443107331)))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 124805644050563) (leaf 94019452690563)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 125905424130211) (leaf 125905424130181)) (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 25841275035683)))) (.fork (.fork (leaf 30239724199971) (leaf 56628003266595)) (.fork (leaf 56628540203047) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952419553286)))))) (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (.fork (leaf 127005338427555) (leaf 127005875298467))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1384489)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104984289447) (.fork (leaf 101716168335497) (leaf 128105521160359)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 128105521160357)) (.fork (leaf 128104447385737) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))) (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563)))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634)))))) (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 26941055131685) (.fork (leaf 26941055131661) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (leaf 59926403964941)) (.fork (leaf 59926672416805) (.fork (leaf 59926672416781) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130303739076749) (leaf 1433647)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943849737030778894) (leaf 131403519221931))) (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 7010555477762724118670) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (leaf 62125695688721)) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132503030800529) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707)))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (.fork (leaf 133602945163427) (leaf 133602945163411)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 31339638464533) (leaf 64325255864341))) (.fork (.fork (leaf 33538661720085) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 9002839869819446395028) (.fork (leaf 1499191) (leaf 65425170161687)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730988573316399126)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 7010591510958326464662)))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)))) (.fork (.fork (leaf 1515577) (leaf 66524279136309)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 94300641436780481776779288))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 136901614280873) (.fork (leaf 106115288604825) (leaf 136902151184553)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 34638576050203) (leaf 67624193450011))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))))) (.fork (.fork (.fork (leaf 1548349) (leaf 33539064504365)) (.fork (leaf 33539064504349) (.fork (leaf 68723570860085) (leaf 68723570860077)))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 106115557138589) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 34638576148527) (leaf 69823216705591))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 96114251527134608588390430))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 1581121)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 106115691421873)) (.fork (leaf 106115557105825) (leaf 9445602264933327044768))) (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 6912811079) (leaf 4899528711)))))) (.fork (.fork (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 48933703852103)))) (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 114912455614661)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 6107553867)))) (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603)))))) (.fork (.fork (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925))))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))) (.fork (.fork (leaf 59928551710733) (leaf 114912724082885)) (.fork (leaf 121510062301387) (.fork (leaf 130306155323595) (leaf 114912724082829)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 130306960629963))) (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))))) (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906966672) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (.fork (leaf 133604958691475) (leaf 133605361377491)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092909203) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (.fork (leaf 46734814781461) (leaf 51133264076821)) (.fork (leaf 48933972254741) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510599237829)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 65426915254343))) (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 53332287332425)) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))))) (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088))))) (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (.fork (leaf 1794139) (leaf 52233044189259)))) (.fork (.fork (leaf 51133398278219) (leaf 51133398212635)) (.fork (leaf 52232909905995) (.fork (leaf 52232909840411) (leaf 50033349713947)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 138003542139083) (leaf 122610245066955))) (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 123709890977949)))))) (.fork (.fork (.fork (.fork (leaf 121510733455517) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701915))))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 53332690001951)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 70925010280481))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025179345) (.fork (leaf 123709890961617) (leaf 8302034753247350751392)))))) (.fork (.fork (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228831637603)))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100056611) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (.fork (leaf 1876069) (leaf 59930430971941)))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705812644005)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 61029808365639)) (.fork (leaf 56631493189671) (.fork (leaf 65428391780423) (leaf 61029808136231)))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))) (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388489)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063176))))) (.fork (.fork (.fork (leaf 1925227) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 138004616011979)))) (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 68726792478821) (.fork (leaf 59930565189677) (leaf 68726792478765)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645))))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 132507057873125)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324271))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855)))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 1974385))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856913457)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192107217) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571701)) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791))))) (.fork (.fork (.fork (leaf 113039213253971785714155574) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 70926621139001)) (.fork (leaf 66528440164409) (leaf 70926621024313))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (.fork (leaf 2056315) (leaf 69827377979507)))))) (.fork (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696187)))) (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 2089087) (.fork (leaf 70927023792239) (leaf 70927023726687)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897)))))) (.fork (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 116061638510494949099438144))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3318163) (leaf 3326211)))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178765) (leaf 3195149))) (.fork (.fork (leaf 3244301) (leaf 3211535)) (.fork (leaf 3457297) (.fork (leaf 3178773) (leaf 3277077))))) (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3162395)))) (.fork (.fork (leaf 3244315) (leaf 3277083)) (.fork (leaf 3522845) (.fork (leaf 3440927) (leaf 3490079)))))) (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3211553) (.fork (leaf 3277089) (leaf 3293473)))) (.fork (.fork (leaf 3359011) (leaf 3457315)) (.fork (leaf 3162407) (.fork (leaf 3309863) (leaf 3326247))))) (.fork (.fork (.fork (leaf 3408169) (leaf 3375405)) (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3522861) (leaf 3359023)) (.fork (leaf 3408175) (.fork (leaf 3440943) (leaf 3457327)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522863) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3359031) (leaf 3424567))))) (.fork (.fork (.fork (leaf 3178809) (leaf 3211577)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3162431) (leaf 3211583)))))) (.fork (.fork (.fork (.fork (leaf 3244351) (leaf 3350935)) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3342673)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162451) (leaf 3277139)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3490133) (leaf 3359063)) (.fork (leaf 3178841) (.fork (leaf 3359067) (leaf 3178845))))) (.fork (.fork (.fork (leaf 3342685) (leaf 3318163)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3162467) (.fork (leaf 3309923) (leaf 3342691)))))) (.fork (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3178861))))) (.fork (.fork (.fork (leaf 3162479) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3359091) (leaf 3424627)) (.fork (leaf 3252619) (leaf 3277175))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))))) (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 3178881) (leaf 3309953))))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 9663807495)))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 647175) (leaf 1695751))) (.fork (.fork (leaf 1105999) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319)))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283)))) (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 1138767) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 9664323600) (.fork (leaf 116557896908816) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (leaf 86871619387416) (leaf 95667712540696)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))))) (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126)))) (.fork (.fork (leaf 139648580960286) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 21, 37] (by decide)),⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.upC 7 0 [5, 3, 15] (by decide)),⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 15] (by decide)),⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 27] (by decide)),⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 6] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 6] (by decide)),⟨(m.upC 14 1 [6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 31, 47] (by decide)),⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 17] (by decide)),⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 53] (by decide)),⟨(m.upC 21 0 [23, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩,⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.upC 25 0 [27, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 0 [29, 17, 9] (by decide)),(m.upC 25 0 [17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.upC 26 0 [30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.upC 28 0 [30, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 1 [31, 25, 13] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 22] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 15] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [38, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 33, 9] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 40, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 40, 36] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [48, 34, 18] (by decide)),⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 63] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [51, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 58 0 [59, 62, 50, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 0 [58, 43, 27] (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),⟨(m.upC 62 0 [63, 58, 54] (by decide)),(m.upC 62 0 [63, 54, 46] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 1 (by decide))⟩⟩,⟨⟨(m.bitC 5 2 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 2 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 15 1 (by decide)),⟨(m.bitC 15 3 (by decide)),(m.bitC 15 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),(m.bitC 16 3 (by decide))⟩,⟨(m.bitC 18 0 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 27 0 (by decide)),(m.bitC 27 1 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.bitC 30 0 (by decide)),(m.bitC 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 39 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 40 0 (by decide)),(m.bitC 40 3 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 5 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 48 0 (by decide)),⟨(m.bitC 48 4 (by decide)),(m.bitC 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 0 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 58 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.bitC 63 0 (by decide)),(m.bitC 63 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46182978195469,81369497767950,151738241945615,327691245096976,362875617185809,433244361363474,327692318838803,362876690927636,362878838411285,433247582588950,433251877556247,59379265671194,182524567982107,332092513292316,464033908625437,340889143185438,393665701318687,94567933251616,217713772433441,367281180872738,376077273894947,499222576205860,376077810765861,393671070552102,27651248167,19596021800,27651706921,23354118186,27649085483,57720213549,62015180846,53959954479,62015639600,57718050865,62013018162,178140481753140,230917039886389,195734815412278,230919187501111,178140479787064,230921334984761,230917037920314,459649822396475,477242008440892,512426380529725,442056560644158,477244156055615,512428528144448,459649820430401,512430675628098,477242006474819,512426378563652,24430153797,24430219334,28725579847,398961164933269543421546569,55572861002,58794086475,63089053772,55033827405,58794152014,63089119311,63089512528,63086891089,34536232497912903700563,178141555494996,178141553659989,204529834561622,169343313154135,239718501879896,204529832726617,239714204815450,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,521223545458787,21745864805,25503961191,29798928489,21206896747,56109797485,59867893871,64162861169,55570829427,408630210234900743977504884,32174977212080062009461,208931102888054,261707661021303,261707122053240,477245766996089,490440443531386,543217001664635,477245765030012,490439906529405,472846644777086,490439904563327,543216462696576,208932176760961,204533593116802,204533591281795,208931639627908,208931637792901,200133397287046,490441517404295,552014168559752,490440980271241,552014705430666,490440978436235,427975384820241810414702732,244119770468493,244119233466510,226525971714191,261713567125648,244119231500433,525629111111826,543221297156243,512434432610452,525628574109845,543222907768982,525628572143767,525630184984728,521231601340569,552018464051354,521231599505563,552019000922268,525629646016669,31947657374,33021399199,31410196640,31409672353,31408623778,33021464739,31947067556,31946543269,31945494694,33020809383,33020285096,33019236521,26577834154,26576785579,22281818284,3664450022650534889795930886317,66311590062,67385331887,65774129328,65773605041,65772556466,67385397427,66311000244,66310475957,66309427382,67384742071,67384217784,67383169209,60941766842,60940718267,56645750972,302267762492004626020765885,274910391472318,266113224183999,266113223659712,266113222611137,274909317206210,274909316681923,274909315633348,257312834621637,257308539654342,556419732115655,547622564827336,547622564303049,547622563254474,556418657325259,538822176313548,279308438048973,266113761120462,266113760596175,266113759547600,279307900653777,279307900129490,279307899080915,261711418069204,261707123101909,560817778692310,547623101763799,547623101239512,547623100190937,560817241297114,560817240772827,560817239724252,543220758712541,543216463745246,279309511921887,274910928015584,274910927491297,274910926442722,279308974526691,279308972953828,270508584964325,270504289997030,560818852565223,560818315170024,560818314645737,379611858025047785011482859,3723878398533908715133967536365,290175846307156131593326831,33946116849130403926258,35421892403824187412725,295012731564574974149791991,394127675786517427570020602,2047355393945470920762701143535250233823491,3367337155829698736959615799556,311907879299243541086212358,23909610725211147211015,2416152841,4026765579,6174249228,10469216525,36780085519,38390698257,40538181907,44833149205,3490025751,4026896665,7248122139,11543089437,37853958431,38390829345,41612054819,45907022117,129756600832294,116561923903783,116561923379496,129757137703209,129756063437098,129756062912811,402469848453420,402469311058221,402469310533934,391706724319651455163306287,31289353326164871090480,33650536567599693697329,394124871286943072905269554,33945864629959086248243,191337842970932,200133935993141,186939257491766,472847183614263,468448598135096,481643813507385,472846644646202,226526510551355,235322603573564,222127925072189,235322064605502,508035851194687,516831944216896,503637265715521,508035312226626,110874169669,3050428136091370625695794991430,37635807919851809476938,379619974628471217820340556,379620269776376397173166414,93181881081063554290827707446968378520659747344721,104431063378,111947714899,110337102164,111947911509,102821106006,110876397911,3060334074553449714211733901656,20203726429766389912307142815322462,295012141304800008190693727,114094936416,4209126706414113260082641113441,29856974723800339790458176694391138,473913975381508598435877219,494455678061052546466845029,24339961177120204072243441976840551,3644784427818549221701916823912,2535534551182010454857556201833,2416735834053376898483818205546,2535592586705838546643873730924,295012731600610359648588142,2060145022143449308805405741423,2139382855178826834701491671408,113021456753,82956423538,116241895795,116243075447,301056917940763964056211833,3050464403865959057973161628026,24989077512599129068293972283920763,2416744296976998214624686018941,2060145021258005580073207730558,2060165574030118826483497963903,5709682305685905030576451060872606052309700994,301058983994097024238817667,36750364204313750999428,295010370147117758516138374,85080409585223917500413821525277938055,278084965896596592349352329,2387025268239992790898769662347,3268312835528038054057002471821,291386101679666085457367439,20203726420095426365493659035701651,102823137685,110339461526,18256357573968612723252797590737303,2416750342639168027681126224280,102286266777,113023685018,102284235163,297423793991242605182685597,309521760167592166357209502,28042366043830084112802,229723062631056051436032419,229722914912994870753530277,301057360662582140735721895,309521760131563357258617256,673540711636446077992197927454062937424554159258145199,33208120860016988361136,308311653576219431745687985,2228521790234018211778360447413,30551231273664879989176,113021522361,2535609505025548435034754519482,51428270746473152790578440387260514138324294225448673028018625,83086161844304760700203810415336296900,478750269027835068952154565,304681923214942141158134218,95994859767789143292211824484821092190853819588892704363288657398533038511554278512300526,27830820602733791791893904268250687308194567361254757413819028684601954815]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 617715824180803043302958996921563984069186589392198856535257212428949542112392638574786862911814297069429605996919495132692725617924212848939788374790661478533131621909677380157768786803468283255835218494184843761337436566676869516942267488219566077138238232101740504450288169130854942626253115595214820061766155303578466888298902645386183121565724633867198984004399909790958808625798647352300039260867774109617038397229470671614720656348756337593621221648667953257688248374817151465673232112828358271655714295965411129574485743728784436644370608711638192663416094209597579701610018740904660607429219086658191326346750101313521328931291913468365970823643247332455981203705047083278637478462263835898615758427070096014878997209111722958980823319306263223808635061835254216326855186348615682242254016342080363885659094859297097717469693483541680219469642463041850960846611176359767697389950382351979180268819547499188487435225753014497197172365386004599507076498354129594860959640465589031280712231758148658584040038977497464701626296809961426879822365828026973828489198600288784407088327152758085017461684130455059289641958927317485487733721453932450356615984334416768417328638876686414306153789991428960390372898924088595541853960287615312123927760935262132688172517251593330972730369481621154681124068212616777823397810115826103987393219877944921958497357960981031872302826241925091709409665338144218095972613206713832497506780707503632739460847415954876522936993356608767902007077241812224265020296766811856700525197513855067821158037187488018111318144248817412362668805335362568099487497560133902556197342564139880210150395782831479486126773855207100546183525003591227523387627725744520346552644965327503320767157634621625562195984851761199907357596648723747956178712455870047958238794501859337431979529903367575936504221428659731825559452085366520796166391077124160137575404527497849830817488252738438297201286487859509410463249837201108437151507695026007637588746421009101506883285757480488532618169606584590850053323329142465252556973113943692717711226597771943288882732773775882367654368586653076718457549839617532033008190776540205040947909267982082794853615781455446877856892524436144237785861162262644320891925799971979075698995282530950167112191588283890502658522693026980525064881293270977456976684522951046163552507709978561772583578115109542836173713797735837108931130417417267022892601665640808547602777056533117412321159179321387701620089668725270175746355049981242307912455379167445701988219450382911464160385888893410039108992108740466217914752881204497156571840642759313037853893284201584519565697139255704909193342753149167315287478848405724761848763316695672711403856958875077039613926193097011146169516942944463593946800050432413449644958218129356877961544857915511384658366007970931236165646193181948064760296777861121302166903266661438979507606411054085440029085968261873051496535003936271061551387617513498368360686101303970059075941962543617233754821740956695322340944771821626321874680035446757789076648831133100462329763951953630226799844326374193581630182574990045131351080658882111628297811036454529982500183866169572113386238404125051729040012728749775854060257715564939265317675021389963505345110541917627279892857807607635099694385961275880794266441085465839813006233064330571046970676645752063373454307664455772223240337000445012699246243851239638754258442968357135631799302459119906284870273742185274032604020488501587716688650064603037526938720508235833918145307769961405409527621945038159937294848965053903778826385029222699949731321806414042861363242752380673027865626167994487091178417634867167990582139368636781326337673782726292201969059956865939247936761214555035247982276798706153968413801645404471806983955541596998927524329141646745843067263169187837522411446335390639427164360734065363276455637186577544860785840051306358947433861948320012097396438450145459511834696015250689921498266636177708786838946664346297660127932725369659335377864380152058644465054331403280619747667877303031341122050169532188325334381226043948372845320137195792299359496056842449012041229329509592527889324825021909836524082188792972173284014560360949213140360515561660124806401797970357456957483010490370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [484784271504135513069195831,10036489714051977944645109680655800571292127831,2535592586410672633658517983832,23446762641284667271572897463931494,21012873488846466820699227309609581,2535534550296548724926894314094,2535534551181992440463342178927,102285480561,696981374102783342633197795423551758406259,3819501137640591989,2535602256784031652815299187569,249921312668153555985076168462700843890,2535592580064181918814509732723,6277679483433974082702544716743624150287820782541453300596,3773396000105323967912179667829,466650384209916075448603510,309522645521242307059192696,2535609512110016986025940718457,2535602251470738818255721337722,522716253564001804333033076292037090874235,301050571450086497807700860,308304126367774272855937917,2525627403204806843238224008062,113022505855,2535609513438380717716632736640,37783417958417406104450,3783299521305122794240196154243,325216689936777163764470662,3783298312084155274431668622216,680645826567454980598539776853850388829066,2535592580064073812629827589004,170161387157173928297901528463876232078,2466236504464184582819367490448,170161387127468202615645079795671438228,11552363195543406936634774857256446512484225949,309520579395827449621615518,24501764877506079494713451443852192,2535592580064073830226040198049,4697640682672969904898307342042710821441057794856653372162820174904051908164704419835740383485623113114325968,2535609505025548419641323295697,20771099036028294118885597464990674,21294283268994875085717825950418589127931586391089128138740703,670505533204448771724302052194127020888318034145580002,470287788290532664729211876,70456873113303106294344707445323273192,9541185580647374165496171786182092711967782568727572140222700128389887929038934298485175786279511837652338132932419208559530795938154036473253467135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 17042689790629549427394775535327570588456588799719275043029253709207542561064020690035348623375233183767168427007216822275372947515823143412800946958603044990527586229756062787160317549704720131974911771688799723031926460477339868451618023595033288792475794023504085058497876100329534606043339546744425031569476793929958777394373446428576944688911074807107060371621828766509028850564204608532833384447203811040126402909700567175874850870346078433980993273716772099561019963129167476106367083909754100937280552774890159509013674928760695004789283086613063503781370340465547842778318693499048506919102686394221120874616596616997058367451511116185511458414536435890260745881271835974351758376151247035917689272140255350776659432588737667915372035847105437790847420396210813037447548613488970396114829181362284485436317429189757668604138048745440723454346990803342777908507427820450870484403244976850823174534773430474266134887118910993278922467764235812622487182582842297290204644471710070530308677908508112434886191046211120989688034883860587897238209270187118326247734495576086811460425520016198165445661338167293033485987386997378732980479898787721605382573328390737011546636014602537354015843252329733626700044508726257325629682205088840348164410226982508246038355952962083136479668295363062403578924397423001076289345613885620115887856084704912369844924795341681385506076849576632590326209631073306129071726390484568101411140378857000946287670714120062078391321284974339980122474378713794888692691600530317814021739104724647241509819444565849866304549314403053584656917951186855970374849490735665887862706832953843829510127708889386974490048226137939590035052241939237753415713042298142185672961903489050874323316718515100319748158014587429293918800928999746039439027537075017745279862863441844398145198496031648462932310275864021293604407227650997660421004167013617621970737194149658332054845556059380138932571557968362234562713080940275178862324650935092316380328463603313815927507181275518929049705699012445147057598013316586711259245430016076245227168543699905663889914346913837134357997416017763248770002330332418588803408450852849010245674223608027437640326798431854607603661277264170678483198671912276681818147048082341639136443597819133481763526857917936996713607603827391594487988794001888040794229896191067130572518635976870943461995714010456419227885453166636844012621169266491512002431796118149792598075979463944660620577663102083822364422221113791824669780657329287959287314736937094754846440903231872088365234524210217820336009187703965440036769762050793271111880756784596131809931936857042343856336449540436607783602953214477774880685165922871617745649789461435580891195268821618869198713676994041728222946479735148329866766129160624207192811341158649755408283063555081337669686430357172805902238658275340557916662071389269724719046563589483495988332975386404892721204)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1393962081319314954311028615905801521632302,20771653708127116907505726464922672,2535534551182010452662828405809,2535534550296548722726260446258,20771099036029327028467312665793587,2535534550296548722726260446271,6277808200806623186573384314427514683879610131554577618000,105505985617,20771653705709708188292620749050965,8600633083084023788327799076557914,2535609513438380711120369063008,470277161668759962972722282,67797605706495997883648211980384343155,680625883360314897316262491129409117262975,231605493615367401438258997794548546704784184367700775601691375134256142914874,231605493615367401438258997794913699095773229944412634749803357323114758706666,15542781568160890331488823523962627032966610871587449604251128366550660588999444403711]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9711230545993820898390093368379521201745875976509401355139319497881796760398592290518595267243237593463033620609970070268043060879112209618427471591626822704430611575157319176148049101261725506626596798344413222335148007788785631046800560287550459594108754253892335983422966571118509068018523283159718683389881123010398670989812666208720455964996939263855156072616361491905194126935912900598627091106524501582376721198348515752001176618696160646572434143760541377911638929431362972807831619559723035683907881272896577629953056689589820124491889963662290543042992821125307444787371114336008042298802497212227704626360576468720087291547349377295342634972399809538863468465720442046607776111779568897220656040436357309335622714906939714611869078415436943903684143905779919718626895542235884633165987742931245810856958143261278184417144299640897988573692080742247727652825718689044644487022340528596507013667348798753377708485268389808689176291007974666055080653862288016304078654235723533417995717739438151093307399716610062413249410588850141776512126860006944405860646402871816232557361076903841708130425401166100837538990526910046413010945165848214276619231303045119191345787980035456934077030045645032749355178314026462563457132002851868171791682871117958775631051987477713696479849783189818257696166087172507023943755847916126318090617930154291626672283003086744763841509674056719968105790879332134215466946264152162164994428530179947044688753999683659073231513533411324534128086635581018556162124672319681290194018041697424183287996967460983649033473240670312879932112333206538076579294155396321328250907006691562649248735749399660338956764117048078079391111164820124458349168624158103790568162778485822952790624811106453781817182594706228356664161641541664304211421889813786511493313804142195804720970210585007014070532286156189158595549148016846044685298953327340862124338738870966072318339831417613116764180591308304450503422137929505195621530337532824616439200973641264508130369744968331736641683414663618872663297024623498994780584147165300524854169380897378100903637786402197941928138586542780041816229777050454013168045728931562616460192123310373261924272633706344844863816049235455369884510485908189077621537800586662339490392495217692016462989326820521945293291543900611720393555707569355837244588803889809386101750667076078970588753441950839454604441796544661327784893350528580231515573711720915559966680461194593290153399229637722897366069365505243187204209383484063532429298940138002539208968654056857509718087010633747008966675202055746868191981788589418746666841725996905235191774561691958345102649139597771430933194814003946015924417267125245566444990182798819935233540778788716245982274010511308489896065515400479163474420742320403650377778022193994909462945636602019001947808137536263535874921464520)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2991152077334816495582799402533,93547345720592347874137445075945715721497390519858,309522645683378482124133945,309522645683378482929440314,301055294375075096216507967,84567037505,3119739471842978618173023196738,664302963572076130396118206641637491349059,20771653705709707845970662235772526,309522645683343298557351537,2535602259293131225968621688434,421287938689360819695609853076444082747548230398749804150384924543,2139382857244862184151906391936,1507556821937203644390210827978399384155736334351021127114026175210361683477839125852847216531,102283777940,680645826161727554313344698854611398825878,1992894264339822927009259099388007521130394,15542781572686669869834455281997015951082492299636114360905649152437081492490738374621,233348806820012627285972958,8544958609521547508300046834455256647010240016304180930315359173891085650995256659009570917718010,421298986805283826596896994635084856528289446052061373297633794047]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 87623453528941651833246574809652835943454520586859258220899101814398456291817376851273275290174056885153389709859765774910903122793633446918305530737343216126394102580782544927412843941632503376172333005634103609502664398451366163256285166899045952403115505697441315381041653577606362968959143239894328899114438612003009921166093710997606040605727109611643977510199540418616524536809269395060726645737540651669487978611751039863113102157628154366200156935838756783697750976311908946715917438777629550785166788205568937794604322076595959778440204163634108120749435982580766686174506872172567321199266699688632515142435323786380356983743414058586849473408795723745944016848787970411244179476464041679466457578555779305954600177136565013360226508752555690127387957727582375478733503646477304821126204920483912019910322687109912936338793032188557225549432772750240706095448446556993904518650982639296549879879718837355652267070649670877959366425713604413704547120239733673899987722599328541868981627222100457617882371894829303337257893789536768296580333742887244102608941788436355274719966260835661504545103901848084477342832770662580984084339958779249388643673212166050579439884266908479094711095064337738692000919526897678616241067428636321401245758724194921557831643396716064864977758875693829686719851034175003593030794753982923201535741808787525939306522121532276648346063053255750217169592185196457773373197532715644410434670537217266423157889365058734413098522241195243471921535520037609204789919607339325883153288783775478220592954520216509785421923210550369106658551876346092211938504120598975811779785154286651002350627134106973069956693901409223764252129831484229153144140875581919904342663613443905437865795240840808442304446973422913742654658472648020948153202582554666832267720410747628785381927915188156196733605972069019219824622627567404653115257656453707603779827293031972404562136789061089722516033981489138027513126196510662178370664753362474795199656369700188714483692972812713364438508115333635017090656159502404908410389669570317889698309309467312372354351381914888889349669550957345591938067449218497202598416856359572801511981886252730339250676579182737942784477647934001160944132186424807662125923365455881214400458149161802787009012443869978506657640017558118886072977656510821026964539190652734753199771508194175027057878573812341289153518509147494185069877443948098213267427431285692829345621209480170190898423285489925847573595182523709626398351622607743794281987463253533283158557197159813583215605273501951965369580005639685628508112268130930400196626066273788348856548074460091205503650061537918676043392621979826571723660034431550686160358221935071525708338003500935088235604147935125446512190331399512032066990744559491553796879547506032)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [348471078423137921349938115633373815904331,2535602251470468586882500368461,37783417958408813058134,28484961770008722479193,28485214002356463540344,93544713905960600978407167175112985448794389682302,1219698294552690255919228737937366615791750,170161387176959206638004697094633232520,9188941602493150141293538676653743933510654092,2416744297419774144189433157773,20771653687573164220604610439747740,421287938689360819695609853076444407345344558744724205629398751652,1881890119114936044387171768741,83086648552810605844948581005076339111,19148922198661741684179673784719786,1121696972879459978442514738794168360180141,1393966071032097936686934186198463467035055,309521760131563359674538416,2535534551181848309879687387569,233350725533615477018630582,27009186215327559358905,3723877189608053071708579174843,309521760077484981921520061,309521760077451992008268222,170161387157184808187556202357419350467,15543218807234022147778521335377718453377973592627310508077044402477829249742561286612,2307099487759385805915600163097386678346959778044997239142476903065182934013867944382776078527681756971019876467348999827786488224255]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 64612554965187798387904203879244769564023597883408465715420000117332483247375426105350111055087793662882653605352385303956486742746570040235286528185190919699692034547050928572771693695029712113183383342192198106119523349203114071460391751182433270907716571919839103136160399121455361239680320365941361175252480804974856868771702111295429229075885804138017978918137397526727902885426945259268792324094057579668132928214061396218837114202880140040893505857888234833762050673740078031805307989042122137624280640737162537306427306017854361184212875412363432358831753302242950801155436250057946803436263560348867948138338229015889487036729852042047420186125210935390898406515068146634077485511755947489858632551949018114051160895992361692215856187464356855451739256359432969360868686108608056243532626826462938350957894628989048406764194041915538606684352881540118202503528143649501796553516250587942894973413650788607876742796775862267171451612020687414732958634272718629549077456229718372835234745115423185045784160739756624079241866514407803860708635989738449647533334557976142164224652827020067124404213848772319298514943668750492992640963727303620131311547855622170951056175589415968817923344398209658731769220660126111410554943571992120087032769986666276440682339745357054988305575640835876750098787265821159784616213334161224765235088120351152587333092747483476395127457088102782594739279197742457152519732592397650864324609464153289650894475566362876611640950929644530442137988917727752333520574690225023391436703089308950742599885514964698006554652372040355769380703196143308649021194584157594573801234630212944338412576555586011446439687509786609747310646840798926809154778191707870716391116344745141783411168244919646794861965467919771382369009314325643592730949419988166737699209970055940737770299355698516394655087479599963943885054593107163102926834290302573167797269117369512652252606592129998667068914341300947001113454601049182490456543126658216140166692183305186046995763512754074783553533829794119783347340573333239316765870761537851575779507236016959523532429190676301814563918253875960270350984399308071185425482718836423275462433154948913942706198097706065925855693671967626678143173438810214635098191953435656697390827817238037371531058202583942860182188130437194446156647312840941213152314926395525416945711632753300290774545318255475638200233091659349825459805478744627055263285358015371510471538796523308326888787881024467722806625906352667160531971634919076496202816545271071917897517511362796011153638875605589968811447785878991693790721545164374021397773949409892093571665727551405514693661881611821644516203631690680889874284000736667779871884463519762712259692152590985597865880279428756066060296847499143576459581227490771313824655034516298031069218104694760680835639259718075558138117635068325191872445728589861767316893475819361179666148)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [102823271065,461828407236833154376342171,3763492480381354750471275682462,10304702164991478401066422056655519,111948765856,94768896673,301056475002715806500068003,2198841456864400492345567287990,2535602251470738833650763176837,51426750328292212436213509403123048102834874478780500763122659,10304702166201142054406405964438503,309522645683343295872211944,3050424501049752422387882793961,37783526058004213341163,102286007277,3773395998924588214412358720494,111950076917,4129922732009881355041239866358,3793203041324257920268678077431,102284041208,3773381483992414502928971340793,2535534550296548722723844037626,2535602259293131203978389134331,20771653668229170118764887961443324,2535534548968130914852006566909,25475964356764217491936660864539647]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 32364180511961325698946733793387949552844226572540384445755562842391644667641628256863697471424485084900850783881672974644216116855779631956171431408556812821748006915398533864883296904230371580619471619287429041574520825660607445970140688557220021867136523224274581515553017796245083864800807431389331932229189600143884720428096486773209765907198202159557656857323217189872663081553256983877735656420334015376533894212725592458088558305396264601376625370563841250719333702974920523557831667541828436065934950642678706740749189583953190478420207053043105068039642660414406251841024599321941633017246717191041848486877951565225292892250487922900261434750489442259411074447806477165152342836453511657905071600176095792118706168616542109460491548990712429835196913581726420740394399022226527516953456031756801706016755187455898190710949057949205254865363516684577595616480847620224911775671184554643118720958301922183748228469370524762177968084621804382246981313211959365434654296152983304096462880558066311611107939602869247364855196270911850898410493752894257655292639886682798075440225352879370918612094915282638287484998571578085260217017244475956155781039810282132190807775322976987247830708798018121015368028997190032172775142919500264316971953358422729289727926847474156068337039009320823698333861038243614657029082555454860688210665181671879622096445132711336577037511957104238351161711797062656461757196150292894720880351234698411568909864859379812130889654920447780578504528684407286142228660234060686005417690635037788324422856585626694397234441175911247907813091672465668149955120944454716986393197452405475704370606333146097238852189437516189098476902652969213044938677861790074185674875597237379083928020409313269596376765067461788898181185240227458028032245454454901959670624107318808876546000843871828881375102278957252942864733385465609682391535879875598608647471140964647495571008485406413441086257877119710575065973971742626715249907236575720858752245191762763440356974452568072732602998657536924693760590917917445057551251153459254409224648240124395017196857240045170171831648240343785321829091141296936618195892646712999217433416723618746599655982883748832812528093716960281527606994108449221994563538289908562781964360077868475875943307364569737499518341227270674214758313471806250197438467010910016790185346554726325483100765534393562075236134969092821428546432655762973113161435697595412354442405864984595299541836662054179685100614324061690135775773991344622475055264603066781896220249374968863448458386029030867068719700364095620216764472671650738060950369417687317500022132922223982548522365832452538802174084906346359753134672769868635321013722192244649085094703643057251572469344545062389753986751542752712282495729627092207390437044106311578862343840524260350349184296265568359813635429075604548144074971534629092772706172863516012)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3525797111177821447951515524096,4169529558678970041954773572610,114095004675,3723878399419406515654096591876,2357267556681259363553881136133,1881880445346907620353327537158,32616672055589132180490,6277679483434107963404969409511394101558444558056721652747,308304126367774272855415820,309522645665377284733541389,2377066133794935306396789120016,297430878405763610013015059,3773381483992360453135567821845,2357267557714277038278685793304,2535609513438380695726400183321,2535609513438380695724521135130,24339961177118580650671964993723419,2436495720376259463441191574556,2466273982050450724810612579357,308303240906033336071003166,1822452069906183584195434552351,2535609513438380711117683924000,309522645683349892941978657,4209071094055505535069445364770,309521760131528172617112612,3763492480381408740881655831589,302266581756288516842920998,309522645611314291016178729,2535609513438380717717438045226,309522645593277903078923308,4159629665732441675994727586868,309521759915355386745232437,4120019211105230444888229420098,301058836456188620449815620,24989077542822864908519858592586821,70456386216624323759461067773664435273,309521760131547963826412664,372358007887384040822152314,2535602259293131199580342623355,115170385020,2436495720376259463445487066238,461828554846790351815908480,3050356800613450082208637426818,59818018515166774244110451217749122182,30992789678531565930422283925429383,30992789678531565876414272769596556,116242422925,1938453072505124126963317885601132298509455,4169522296563628091306930740381,30506011840789780536677421177150626,1393934165665619885755684814189303952743647,2436528362258832773967503989985,479948568225676996370373859,297423793991242607867567336,24989077512599129068293976579415273,479958604479581744309411051,70457359891139638563532955323616926959,110873779440,115168025841,696982703006230821012279327862065770962163,30830520495764186410572067213319413,116242685174,3773381483992360453135567297783,1938453072505124126963317885607733932203258,30830530399284500837764636974947581,28558900509164714169720504127626494,84567104768,308312981777792938081492225,461828407164757958756637958,1257893376615039338133994249483,24502240263406274219370601326877964,3783299521304960605267365436686,114097167631,3733780710070000138491606801681,253228318989209752806616308309103353112,1257898213499594034883698892059,3723877189608053071699988225308,3723878398533908688737902828831,116242881824,3109858930269051490465220042018,309522055369566930322857251,3763492480676610742045980368164,28558900509164714133691705498049830,2436495720376259463445486869799,115169991976,3773381488715303467134850047274,84567301420,3119749143249625618192473398573,680641837828544599656069614922436250606894,696981374102783336583550534367036677168431,5709671416650001142840271284790201343992962353,28558900509164714133691707108662578,308312391481982579375709491,85080734083956028483959120700346539317,3060318349957280364977865235766,77103986340849304360926141043612720440,301050571432061101766024506,24339961177120203982169250405424445,3109780340941191465814249512254,111947455807,162184964378319173067663356096038968640,309521760167611944681119042,3763492480381408776077034003779,36749337333016075902278,114094021959,113020542280,241814238730091270764698953,109799775562,24339961177119318538449306784013644,2535602258997712979467032632653,2268127411667032521142139198798,461828554846790343225613647,1822468994867658184605565197648,372366714822651027402136920,116241767769,5397335743342004957008384139956039195459460442,2387025268239722568324058226012,3819512132756872541,34831632655246777523551,25475944477188039748974511996181856,3050424501049698372594478259554,2535573237251068064956504907107,6277847114750646055891840103395794057959155416748606791014,111949290855,297428516934256594264890729,285340734711801393967177067,252695751842387430690397549,287123632921345234632269049637967240560,680645824944624516937202231289189549874553,2436545287220325404174139563386,489630011036498777707060605,10304464406751048211630740917886336,3723878399124258614864468778371,32470161148251430591877,454574999821002989960437130,37192743583977506774412,275668146031837441188994446,3783299521304906568672933289359,696981374102783361978372380764608531013009,116241964435,114096774548,2436495720376259463439580765589,23909826915584906829207,302267467254038449236811161,33649779844097590304155,35420667275173707652509,36601258895891119218079,23909718829193849740705,696982702356688631741398027796764844826018,83086161844304760257265753474571836837,34684040540910610685351,33059484033738884521385,288967363785980987213880747,3773371812585659403318149389740,696982703574187872805471228387572096933296,32321614270791040507314,3783299521305050712447506161075,3763492480381300700669818609076,4090308651047825020622488968629,696982703574187872805471228394173193690550,37191554706249825000888,34240472037204135484858,3793203037191682791817545260477,3773395996563116707419159272894,3763492480676610709047746141631,32026394321216353148353,37486702611429177892291,470287197922664710911761861,3763492480381246595901639007686,459410703171527897864084936,680637185043761743939122031412482794528201,304684728561435151883967946,33060384698677232180684,3773396000105323967916474637773,304684728561435138729614798,6277847115115664653301389261708148487939088325391985057231,766333278002964003490706969445477662925515893169888720,6277862078334847772246122850174057952188107560847964282321,6277862078700446210808905368896456179205879675010172755410,6277862084547166471115746995911983950225569553996007775699,6277820169044021992850682852671458580359023058545781677524,6277862084547166471091155953411977345932047555367070506453,6277862084547166449313084470471915684276072679733904973270,6277862084181568032528373434689579118914275441204862033367,6277820180006622480879902698638055477647535866306989825496,1897368297227240900718584612961046646610460091159769553584816517159557021251837401,766338759927525437819943435411010352753511343060327898,766340952179981434174320740938259427178040826959142363,766331816322898932928060840566697544414376117986041308,6277820174524876162076278207669992634483970325631099903453,6277772283674250161570828415777935863759379900352523836894,6277862078700446210822862587430189502768582768789181341151,6277772278558369933823859154326860133197034972948213439968,6277820174524876162071625585106753721883785741503754051041,6277790240413894105920013390776829839860126472971044167138,51428123564033273360363294143993284789514236651892821307334115,51428123516135114646275095236625778958989855487800164979482084,51428123608937181843806094954936478316749688748672427482324453,766335836299906133705439870294160604465382625107156456,391706724409732243803741673,6277847115115664762194405619316520907704954269109908315627,3763492480381408751883483225581,32470161148238543101422,32174472690159508332015,34535655966783267249648,27451890065298370403825,34535655962384952008178,31583672463447323909619,29517529023204852637172,36750039967126250626549,36750112020318482079222,340930363327552033328274935,442485446296811935570009592,442483380261475680100228601,324003335781555780356021754,355439244482743809678220795,355439244482730615270088188,285340291935918021595536893,406213243949297436000263678,372364058473490014717517311]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 62463543924538332924863283191545671723324607590803212901577377192449397714029451357531282880806616622817769746805422837294057280527415327697417111600582392197068209819818277682369279401791304189005534677252216103123681359087148354251302780413685578467207884135971050105538418117043093330185235175817246229022825541245159039233985706597160196205334848756717323873110025005328220290124719040114866335280542262962464675391385374725355863591392652941071449141341273307961338188639710637756353805393373006366130577043575832546241628254587089486550207158399473739102589028932513528672256583405236721706187872829728042524918821824212925654836519374531745752747144797210889406724711156135044490069651346312392756940048329768590738388881170455121532497581265045472394919390310864072043867395463996444387702367006213316528024151398871880622497995574871038123450349617994703028941403140401777481560032166147968502287880062580655203403512016137469873910094547908532655411904156254147546614775860110031298505647727974575401767304834899070989407531877282917998113765750852622077525516041942091962534244437693293903701441659223451198624677718197901531226538244721135756567074061053856761970167276471590744096619223720482946268134125474528483584256069520299690884006089548767985653892177053367644894931824859479366254477465376625723109785808358176061285232834892973652289152605452478077475195620048269501284219848956853590706700706691813462349753805751910603664998606487408043884480944288398205025541148688310060552327742762381042804074066561821283131881618898595376913151685397593136266749567760858878336868587877360369498784306109469614049758911534704060890622889600944268925818699782366709094896410220196818803765533810570367587655720052303222206742158675456157882441820389054088779856861576736764562146385702489076074909832090292453192192355130843540381897824764194022045730376064202234222203846458811002973991461810540593305366493639118001297583508621236880750418535696938686978501358478218024519758725856357359812905065630298935979817564191049429429120725844903286530758620735465516140576082282758042492321126659833748080136454285435120711061193523991346923690524567013114726445574024845841344526083835389850488971176580112669064416001540437154629172547613614276479538721971274910930635877110736089446848857158947599860240341146465762326227871524009219275041891676860361215568343501414584690141965838772875539401212910366556694256745638487260472962705702014135696304596594783818472182427887803965889938974216734200301387827882766018731604368406045984746736157819666383365577206963157939308927726370619516149945182207211124957132492925084952173134042144164928784603435719520061781938893611979744571684383161715721977790295782299529747120481965174396495114343341365897526549591720364666494002246870611874424237142858125018160736842875258465589278952782444446373263256611761035617047321884988686575338201779130179725886745575600549836556135443884976657845513167287661907100508338757793964574944643172681265502786227975936693652147557516161460397500550390031576985051631013731374890978855110178726114455166548333859393495407595306951366219768375074669379949194745063148677954379078139852442908479123822945660778246227807153490854801829572088830483932815329638039013624761763986472546974196117313553755856190946426164397509902275607939644329007936093808452441196142344805043067051728707284135174259537004792093476255316253476121901762904575312360168918993352448368217932009985717219937190718147008238579647361351020200875318894598821141559104103246130398535355116873608576716428414745109084870782445621934856199445038277879865323818301822916266724255604036457916575353802140959292037407482146933378572586332034399532303993227683199737606628833310722034740121920080838)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [379621450313938522672111104,308303240906033340366495233,279289906697023172663090690,1257898213499540007081870237187,3763491271455336935668464655876,3723878398533908715125376589317,3763492480381408787059264888326,3109856503562975099229216087559,30911660032861337989466484223647240,35049271596843900279592537636478473,696981374102595161235098419262847787507210,493256788495342665231179275,493257378863210619048631820,483583611051007752809291277,493257379079431785848839694,488421675800973269150014991,4278468280955347790035913350672,3961560468077506571460467695121,4090272371908672979719595073043,4090296556919147956344774663701,4090301392622498481251604569623,4209114615680069486109910998553,4209143638755366494641562394139,115168222748,113023032861,105503956510,475112864947218479671549472,475123491568991181428039202,489630601404366731524513316,766333278002964003490706969445477663087645479755226662,766333278002964003490706969445477662835443900622478887,766333278002964003490706969445478548711505002908524072,766333278002964003490706969445477661502365214632681001,766333278002964003490706969445477662979559088698334762,766333278002964003490706969445477663015587885717298731,766333278002964003490706969447897285794449799316413996,766333278002964003490706969445477661502365214632549933,766333278002964003490706969445477661862666381110451758,6277802213400281116595871493697353015571269912385724882481,6277802215593158053350140249444076947126083188783318474290,6277820178179031668812456431832513446602824500398389632563,6277844123421857698325868281004812670183962658385249607220,6277856096043270713082574205590962281974531737378679594549,6277802213400281116595871493697353016751861533103136448054,30255578934535570726455,34682797512225863114296,4863988760683454011,93544713905959935634331665504838501800886482148926,93544713905959935228574533497503698859455365422657,93544713905959935634331664293994220802591514074692,37783417951811477478982,51428148119888562336933666786243341785521603764579681980292682,19797969280834683930489893802909261,6277790234201620095673674460644118454878809339941730295374,6277679483433974109933117795776255655296638279536661143122,766331816322898932928060840566699020568233180468256343,3723878398533530386369204690520,6277736354847455225301417059856988311363447774511155813979,2060145022143449308805405613660,30506962616218127946426125511302750,3819512132756708960,2416735833167861145145346498145,15543241089076526839348606557471102815499835863883678931536390887300193778242887786088,2416739461273719756116578147946,34240472021809630518892,308312981777792936201657965,34240327906621554663023,3763492480381300689674971225712,3451258262443348096538921088431011594661438045346052500743847982669425,37192960029468036308595,286545674791597047582170741,249913038346299138246847887147439758968,167502525477800362327216208234809532027,421296175056100065825070868361908221237637211002315903537071431293,302267467019816075650637442,2416739461273719753907621895815,27156778182317086842505,162184639830051325739460439622682812042,231612340970122180263499098261845756231697119482799989946088116176801716674190,2436525944407211570107343937167,277154422952952319775800802829289528979,2060145019929785945975989378708,2416739461273719729718365953685,2238410805652345438235759320727,2436488466673677744489534299802,34978377824552296488603,6277847115116021595895653592226847140853291518527169535645,85080896313483610685307660606423375518,411048357058066173695499936,166173297343346817027320409715485777570,160190797717480926928280161294508760742,3486308759976618446889656786599,2535573240645593299669373329065,277154422952952319775224271699651993262,250569863037254002317148130494045101743,2535592580064181918812093324976,1557302272904089941304692975750123599896241,77103986340849304360926145442464538290,1257869190129599562512445382323,279811905220486822755186768686405525173,253227345304788505297110627480798633654,3763624253738558737806075502263,83084944444126711705341313534976761529,6277772283674250177904382027982982110001361057077397987005,277153449228916991009379161167478529727,76740610311728071337605058580346837060426999879892371410984653,2387020430027524740010880540366,291384330143556117121474256,10304702164988674459872449950359249,304682365432396758633717458,10385851615280202687426567234559701,20771386273175961623628508639796952,3763492480381300674281539542747,24989077562165678022353925388541660,10385831797359241744817104956595934,2535534550296548722721964990175,2387020430027524740010880671457,279289906678997778231402211,680636517184281176642360187802761217318629,299846662153940440689712870,299849025048558531348537063,36601637270827585773289,36306615475246240866027,82955771628,2535573237251068082550570000109,10304672454427731070294098092793582,4209129124560900398920000544495,309522645737421678457888496,95841591025,3060328028448395935792596393714,2228553227175809090344280792819,307100218566825491315859189,3109858921414632362678089490166,19148892559436573398894741836930807,317309547632615659758158690172641915485339541842370300,2268127411667122595333709864701,22392978635996709780170508754624266,1125473186273193690495435806302118689965776031868657422,380168002392596665094567311982422365111180523290697494,766332913118225510311358477792209425718156421194227481,2436553755900015493231129435930,51427657673417325155595808851742751214986557321913364999741211,28272734691963934466507765224744209949462390349223027416813537946823466786,295011108088942715088805667,28272734687026617202901414938711021639978111699295888401482907594851262248,51427927431550480570722165231647737909658608722117752945811247,2228552016921805903403476983601,6277772283674250047233294187434549237947953623733456248628,766325969691890629473492524704437032192502112405856053,2228535091960079097015898349367,345601694843304233347258524786789875762343050399894191335121240141779643342656,51427853737055719058528792626035947334187033170445193417498435,37045314008291889782597,19960198792695831695346796050292550,3451261558474806237173387197750837340026134141866146362412283073044300,843985350698011351465676320565192400904014,2297896001934901052658784935759,295012731672674566862413649,32911838036754411626323,85080409585200949090504828480282992478,51427927392631421827220295317182093465511114407361284924677983,309522645467177112707243872,309522645467177110828195681,6277799224629878876918319254293011584577355417710138662754,421292960738577997710235181753429037815374130168980842872623767397,36455018197933184130919,20771574470294229302108401752350571,51427927407601217946085968112793785999841266432537137344061292,93547122446337720876778284313014439426179850477422,34831632655242214121328,2436495720228595419067758452593,277154422952952319775224271699652517751,27009258248725089689465,51428074545133533755835641133180059483495781059765590669303679,51428050016225413841858288376144645166303820004798671235751808,6277790239316875826331834674337184147732066323332605583233,2357267556533577324573147832194,24989077512599129068293971209985924,696981374102832883206426034821534257520525,696981374102832883207163850541287111139215,309522645611320888086077328,2535609511666376301565629472659,3109856503562993133419739553684,252563705030938630862013134181615443861,10225193418219527299371861103900852836386578952683818000286,27156489905753658498977,680641837260320210849177688211651086852004,3451292824869593006636172583796853591589071239428184344939861166694312,5397395638356549710617007072364220684852928425,1372180688714170281162906493997685132107691,168822178809387606603971444087015481261,10142403264407387126731452154552238,3451261559077653250955206699441652526196128893548430549720818404204463,696982703574168047623575859793126546120625,295009779833293012843765682,37192905966481298562999,421300393881497390018164178482705595632965613769323089645029203896,33101942368427631102561061720891321,696981374102783355926363648201103472467898,85080734113695610434880810926968807356,85080734133492979066594167933251493826,85080734113695610434880810926969331656,285340291485461300493066185,2268172147088005049414071230413,259947093583189105867268047,2297859734160186512993977933776,146232605647929935602783222625344888785,276876482852898333780484050,51427534977983218953646256083615045250874759941368948574298071,362693684952231313743912921,309518217906306064357269467,461828554846816746537983965,12550423221844099038667364447738653854326127248648146749792765183917180098245017736000846488313828,30992789678531565876414268742541285,51427853832837786533509007937487671426529792952765414274146282,6277814176886684455386815506097986907491198408638470725615,3783299521304960611864435204080,24339961226686310250395827815456753,2357324384901914691888170344434,3050424501049752422387882270707,51428270710547248419075674231955712047816134393688640292560889,304684728399065841694842875,3109856503120091105275994415100,1709747439026171532406991999014190632574974,93544713905959935228604245269290828984347912478719]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 675706732078264766367481468996049340134988706516238260288561539209637867277851988384784112124436186359938695715017669686316504962264520522695870462173295315692192882298838180671557147381303416608722236555994487432448111064973754999027505239111881285554236615963321620232587950681482721043075291074767881717011755359999238638000080932422867268521704005767168145241736137802989172996581320544859813167836071767921328313555663479369459983646429728126383628124918922422528667990925943707930235464783902546894120502303481888878445568448661755894503972764440548291962797762878478707673498784198097755727375362021326782205687856043255659928425928293613022276140926709729875431826846601228000206428144862064156901754287747040048412008089694037294813497054312599128298682082050627644638259452276275904887247703629223297530679212259745681143326704570862109049604685410240869532143728935929015262568425555505611016582074049407426629426582252554008141575609299342680257336146373061340633008649650596137072891350331176295616699576198684263205632345532174193486106485460245793413083970967980510078426964386298271796900874913274905662243979459274512037777551099246313924522629793166098619070939299882507329111133345896192152372523272127036690834289116683874305496899682647959025358556347903371273916655440969710526502365475862163957382333429629138201380113924219408556274876940596144891411912553472168693601417142431902516146566173224679516782933124592034321951843301419748060578333849114200031813272033221985484490733700059415111255649912316178012202013252356594516286919954621084794286978224429923926168990015895103355885288799222810029523283456415584008092267453910785271366365826940865051613308904770797174187070235661020623248086169361137046499888640631407362932142922263234920884347092216659121235351526854404498614342707081228118561198474752533784248018266970682177919972130307833482580925508569714918355397222098281922054255596998389340928089314304787388955493764515762175739881397192674217485009090341065126726987827886767956282557570612996308225559588700749722785352148447434037735626344263325309743429686899410860589775640337609452583562185213446468655288961191943088506210668409022249033679053646798374951670047740592465905989593490339375262527657447214797341970471472515218259926838184687290198972439358789696068136116802702839092223200968995218297649124370252265971166649544333411109286009475014935548340055549618395392406716176305526572646380959213963572509676725413222203652796932083520049281343952706727470381968865628875418377545598062468117356196748122987528840238304085812582007038794744919390024174598864416429262033686018804576309043147413513021399168306982136103041672866062263079955758438256014270978649663562275000207066218014600157591756059463029725792330777763348699103222738189173618637772235325956714306217334445839771616987483267493032008049381678774717408030013587144428766674426528887423018976683690872480594023120837951239263722946808755535228037357744502395034834754966649233697004253366047809956756311292919512104426796038936196886631790178696395002419224120167394259013842154354270704165583027356185032376015115253473821237962612321768395146375105646680047706725510015106950162245515426483312623940050516484865634810717173167644938645088447216984120506073532174086207355542880970727029347779332397900147993239271046532426771537984358952135490742021521975340581549921625627588171529235392020101732291036375645667261613151170351537335357478557138249985867799550075242006645693676115218753813987214933378797301885223016979714643556104415805728007220207630805626937466327442299119241040517671198430252550558909651021745271639459146844826767231194373188247710784820152943990428044896663108784213562818861506105018808127507541242009127439351943820426)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2228552018249989541686609059920,6277823172795708175649019069137665058176921780912496484434,3451287888354866566348388548940526220668402345569253241242823102472345,2270449032992933821782380903406934020235431,766334739816751874817532963313759128848804332202008745,2297896001934901068053290819754,28272950381403066911525998992920790799715552024806842866544255653796815188,421295773125354737481804275247378980345777270842686851353106882913,2297896001934774965064701190498,2287990063768852693607158784355,127329198551226189978428628380905334142802776038222993570813322367267437119074287804490096,1043080796413635085851107355686251296782083290466230238975049754512366737224114075237081686430,23071090460762557475080888540014515776897722180699085409231679062101253289787410850294,56521861285839243077672844391446170940192788649174265259476707371203829603086285788426301286675581556380686262783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 37431596537914213022130899048387672004040170612339218377442561276923998946510142389417994302136781731741301434092569533309172544506415739820349715393352406506372505456268747405583946180901967538356533921473523802750834737502716061972978028142499860976899455832140820106057053505025752565141650916446240587243265920952191356492390768337681131176742556338098346250246020999560262701167969957100475510208676461971681063363733365419725212057027915973686013525473783623575460120496239146001894293410650955138366246243562934359519559532801062858478695664845341496708942536759709270824574603138845736946171776627903376693295790803972315525820675340535884262377881594180546092742230878938774773331616905861640088929526825574538594980530845070096405972383453593048194346786532649541164686852138460580108787847250274497169083876271531213119851862847208104008460726611585252474352066951974767814130624786575746644771895105368456045908360968811044726240823457274934442354691791402777380877083863489291538469910308135201900400414167670592842598951113692788381218964346988553098515507875227046793549391487462446747802393702500702093378305276987363804197254390225513740346355862557636546697086800201504887061702730452382626717427988692513671222100269641745409846307507180405078439651053866603960754153592550044506172764407546351736176050987003778012137350134014632798994289783183740858443502672664839219077441977417138797262539323016159357847117143879211236608100764066738537540068490205971027583596480371823595073850608310046821274781510966985192496962923749097822184923935436141337970325489095176289501260398363663770441295327944266871620106894865523147768413729242812693830264882571138880489602188195009868782327447484344960972911844975821524347614292218409109814260823466891423678541867223503393681430153119135239024963187993965785086756889340184095419199855041001957407159305884127963110449410544548921709719146435331899217186224744770321721826983385030278768627112792160163292008127019834907020114105190342524409153344420603371827534959454264837588916218288792457792611943413907219724605424201720875239351622399512773674720024667061628712441572980755459522684052572808299281745851701417470708371998278061061043393628775152893578605845738152007833994541251027428593979769845747813429114252032527240241701854271156256590149430207171514186087878105963794149962900010473786622313542162643878077323793874499647318892355261150183164184112396568978068239813429311431553781263738411211154432715828698443452048147761446715087034526970107525140218101739902635054950469272034490939770834215601961404344429256225344681274808803588951259660786072943031960353957260931110671040089364098526143871056620424518239118542121012410994237945529939126625192703475404800483909418391485448196111891506686438728524746500014884587766488413989066333297839102)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3451287888354866566348388548940526220668402344359736008914132517954115,35421784130496021439045,34481304692310739782954165007098439,301058541308287839143502412,229723062631075845329592909,301050571432054504695734862,3451291176552354561784150748350212956171308521388434209188235783348817,36602375944750834131542,34093618750726335111768,2436487257009826217531498340954,2535602259293131190786664997468,309522645232919560387011166,3892234614885201898028365324896,51428123608940468795220615385908357723179285926105746572223075,102820192868,85080734143402544010713867017989530217,461828407020607583086944874,3050356800613450082206221509228,3050424501049698372593137066606,6277847120231277195882726046659612180645216740458353828467,6277772283674250145237274803572889617517398743627649688180,3050424501049698372587767833207,18243686561005654557808087485114705637470839420,85080734083981415483268999769270231678,766340951778698689029667164760586434461897690524852865,3423140386208719491,24989127097901136785827552086336132,188758245887610907264672341348112573065,6277790243337075786543407472169331791038873699174957097610,421297380529373433925429958330531074699943975815243591030817596048,3119683859484370893158216049297,6277847119135507894145259495052198756073451039640205566611,309521759789204022328337045,261155133526676654541415063,222466703393909317098971801,6277847116211790881299566450360912112476300590133934465690,6277862084547166471091155953411971301007801577041844150939,23204334450932379557535878146892445,51428270734498338232903633544356103590091138842371701878465187,34241282748907394605733,20771713103856247173043953062552232,6277847120962206420509765669478284676042763964691858760366,2227012519653604516969650643044061765903023,766338759882994726155201744328339298126560427836351156,421299188653489170664711333746153750831562667191484569808216171189,93547479203727314449488581177599095229110697796283,309521760167585557207360188,6277847121327403423880903235312375805182429005200303235775,30506011840789780536712617361973953,6277820180006622497213456310843101723889517023031863976642,295009779797257610433045188,309513494747086293048271557,24989127097901136677734560738091718,28272734691963934343887162560313700164043630092776600608048981014258033354,301058836456188616423285451,577178715886279451109385750502753301635789,85080896432393560500852723380489986766,309522645683402684265079503,631635859755516942799583184777927449518802,2466267935355065087440246285016,6277679483433974082705875738447932259305994766407374906075,44214974365898902536844484252674918008472383726301,2535609513438380704522493207262,2416735833167915194939288625887,44214974365894249751705042562472903095274088571618,222468326869545973668160227,2535609513438380717724418384612,309521760131583148199027431,3050406367162404153156858979048,421299188653489171395685159863590434896518234025577090764733063914,3451278015328479027087712024652974444822278192972948608114266041918187,3050387024349290319090063024876,2535602259293131225964594635501,301058097577522590191428334,229721881895320141384098543,2436557382677474330519436206832,3819512132757791473,421296174957990419656121439086703077404804328199632957645205709555,6277847120229849926408625452580727736630757379551595504379,766338759793682852344721643389776659170023263889171196,2466271568626570575564973417213,6277847120231277195882725965391309973938441267971844645633,6277847120231277195882725965391309973937828778422522258182,51428123614927877055225466016653382446053732846242094975984393,766338759793857079575528071947181392960593881309029131,421299188138489840218783608473840387639876731488698713116998279948,2228552017807249618943145878285,29856974740725743968868964479968015,362686601186334227162309393,766338759303180795511276277663826037031421936972243731,6277847108904015085702669491864789520275613711516199985943,766338759927705106909677690919719014546235316675978008,2436525943521749829172438278937,51428123584990841464279108599554712021593554672148407813317405,5709671412662073875523514545575574218505495328,766338759124660496388802949143705110990572418709758754,1941294314267947965133415949092,35049241881443712377145271124763429,281713809660911340265546534,4413800345921790763,2228552016921805903403476591405,766329257758353302189888338502999183241351301487305518,170161387176995477069626962895728026418,28272990818039290651369612008010175281149972631646603112122173632858727222,282916093842033505268507447,36158464879360094446393,36158356792969037357883,296215310875440560202359614,74445774203715786664649797383481402179,3723878398533872664338930377545,459410703171492704633398091,24989127097901136785827550743798604,19959713518990767974763075358466894,3451269787403786234566639088063778625260874912769547561508297296487251,27585225986602111447124855753581397,25475914764209097524529881393636182,421298183900318839036608791596072455357136593652391774716832424792,33507541039267740267925912943698779,3723878398533602450560311927644,33832128924828120125821589575050077,81853547887129930875219642709465898562784730424169,2535602256193681858646504383338,2535573241531037015198573437803,421296175129671830619428506976152205492662202650715236338989704045,2060175245436675758910058472302,696981374021623979145520266242244528087924,2268149173217337386396398396277,243021246520722781740606327,20771713119577005320567209178243962,2535573237250959996159244411771,30506011840789780536712614140748668,3109856503120181183866148922237,1822468997524277513190264513408,2297839182273679124903813587841,2297850062753755709945628730242,253908023169185270478725872963636601732,24339961177119318538453712347702150,3723878398533818590357076353931,30993245270689906310527308119417742,6277865072219836671221895477992451617356381838278210790293,2535534551182010439466004030359,421300393709845909512129620464824779111067950405811109628457952160,205375867702510262222590531748359709605,20284826335851861729320266833142694,85080734083975374691255843334925362088,924931777783629687219590047155542843048823326352024507,362693684952237913229599677,6277862084547166449313084470471912057498613835846380856254,35273525725333334074303,15416473566350498960768513977295809,27585225980556892053241351174398914,5709682301696517132684382637595283649372758984,37192960029470452229066,3050406367162404153155515982795,6277847115846772283890017210899112227261119901303165068237,83084944741267384262372136243547481043,37635663597914204382165,6277799224630012708612099791706937875956959902420631462870,307104349556640688754140120,766332913162843334262031929121527104550854643741533146,35421856179289668887515,37783417958408547640284,37635411574486292734941,309522645467177113512551390,47815762257045511873503,459410703171512495842436064,276876482798848542256014305,297430878387744801109091298,276871021877967608932836323,459410555597586292834477028,272040041290279719398941669,372357417537512892522472422,291385954105702490733388777,272040041236183747312165866,459410703171527889005487085,6277847115846237066005252557093160825257824120814412669934,259946208121428378947199985,513811036672437910421021682,279289021235282238562313203,233347625940143951204361204,291384329711228145885455351,6277847119134615749999784123051451698869460915040260891644,454574999820965605759788029,251485055405562098671166462,27585315141254383047279813516207103]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1348660801778357194524855688321942767942562440655044686426751084570968045447081386083754469896550078291300263384022987817449408940898631093782643870283746235793940393342773833749164487567221861243904336995793370104721715113542808762071443857041675859921055291721451729327969413513236421977168443811801950540263138479965377295162307070352607484492918497597703905384834394390831373711600242731732391438364987379982429761620854854419525559520597016423961508629002766631313900775895866732865783118966194286860823815111571187037879865842339496276989679974854199321893303011202988524927569276634217512926560765259459412763396387155984997258144670821475018053857252021101902401738643195437723154459645749149257661873825828888124406680520582915520718675141727382908500196350495684560374358701397933864780474367999091831564316937797032569272347677519077772107044735376661945064687551204261253071812163949230880985592285935186780842576124780845960572896802687562238447610899197424941022528370530213375781660237092542781244874032311595420889271280904402496388701501970865431570848629459060198873389176055667804307894502789521134564057100645344683370676896760682950842163306299417783588136069735501035043834937989439777693288417970972492522667277060938512930118786732103091557777583087813614242177096007860495921151693763977090799032266629470430296726992930957473292208639992162954336784528718268067201979400130600368289654120461454354275632237805694558667110398692535018479097052820051003226473515903138235737690701146388292625687815535520712792263600744913974745422013275941183902173458389863363938484308326500173555324686964338815382056321979969898424269457808479125733660562443843816063325668147977272482751176883857408357498955482587009565711628597199405608390502773857508001419212518859055742208208391514077532959163363745535909042839490157291033039827452243139739971321601410086993371500888034583920889886129938001757558589643790918696902303818036114168900242830145030940574112109890447365054958675438367306394267224157401514599717723201450037280255780489629122110588544724215769956177613001727713835681536238064133082030530237446377889866324505246545267894172528404640976003234113578444196996531791524511509094789003324553766249176500740759595772983977670486881987329341828102645696212522560608665050101101916587608687648770092755521418143501112097026002647351616314520117789026096012592869994085561612533885652322625631139009339532773515943911606444691181886359656217670807791628777329758913357936335800491425046568832103878451817173024938256993638179650212239770524184382475102962219137947436445455267124208736332062851988888910719134184135628656855471742151506865290302271482563454398466441793720948495678203788143948716181103296221329609031749232208987776868955051906744265772716711450199211859898715757865886027829404708959730776086275704085514326969594266950326715721473125691274691048023802278918452429339640077786064369233942253833683353429626859995649430082272694474368355445687339345937611134283002873940877981561641956724656906553419832555111459562546173031332801163589547331257126328970973155579501750075761117783391316223273820873457241157401267443149022481364773420766236217830215545724591808567254251492961586656256501320485068756746590722651047866146492860246939496585990697667166135278396264450664081798746383829621339403098500709899303665780847072903919609520568126332646433217242570842372231610675197214191643015406694898279150830254672011790233661488721546901795670849682924101872557872858773900584138660889339284112967845577024)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [411053227052551430178743297,1267801730861713414372449494018,2337507670653596717376547759107,6277841130997745819804155411676006251427444700848051364868,1238086335987229865071686886405,3050430545678850488933465334790,4209143639198070324804252410887,6277865077701449065782911321653550954109559446434718589960,3050430545678742395942117090313,3723869935610413561351290266634,4090276000014495575089557382155,51427755753133768386160706417987329772053343924314244663125004,3723878398533908750318340187149,1238086335986941628096317269008,10142205132339686487468421257012241,33832327020622881016240913838646290,10385792185693475230774514389132307,23041778062452503310179474363819028,6277865076971099660531033494987026277967980730105925641237,20608176124192823071773857920721942,51427706680341154477759310943283566936740389506998993929282583,10385831800987052239343518724269080,10385831800987052239343518724793369,51428270716533924500986937469625563276008401750154448599426074,25070296340730316931745904729924635,10142205168611741242949953351459868,85080896363065285472934564519535354909,85080896432395979681468193672747459614,85080896432395979681468187071650702367,83086161774936595842370646887915398176,83086648750910034172654521025814078497,277154422972770233947747054236986680354,70456386216586847059251190246918005795,59819560017913150879960194246011724838,83085512351595613066579389929799951399,421296977813957455179237678743723844867789218005265652323800491048,1897368297006196278245146693728273236896586285762084407317932951937829249427612713,299849172784728667197678634,696981374102595161235098419262841076458544,9317956058758073430759218042018397655946250032988809208887,3451291179766721048875208383868816465417360602027853548542335219311673,372373504827760416759915579,28485195987986680095804,1881890118967272017599482242167,281713808976379604833346683,461847149182795861154800765,24340129601038615233457584094717055,631639182581701491216328069953291956659328,696982703574088819461061451322748981093505,421299187868698787836139801916825205336114668643857530161768866946,307104350925728376260306052,2228535090779487476296339367045,3783299521305050677263940297862,51427534977982853444432450172859781614954349650605336691483783,51428221703620860978375996202523828029981775646686315562837128,430393531643407235837731978,297424236695074984881857677,16308968923225959535192349040288913,1350389322679107626046644106750268573066393,309521760131528175302452381,2416740668871193653455987451038,31288920899224704033952,766332912582893288012395179019606856113134543949964449,51427338818553622521455600174931861219296368059356196847920291,308304569071606643158721700,1238086333625308026694462645423,2535609513438380704520614159536,93547211720097247318826050856269448365433662383283,3451292824467686847091017090821554599749663372320281664923662185571508,36602663981590121456822,3773388737547332177506926929079,696981374102704069735262414358925120709816,3451268139488306865612656393507933084547701164523321013133526519162043,3763488852275622205095306241212,2535573241530982873046192792765,1101550599175946048341196394358428996023211274939147456,16958124875201041625426362242770114,30911541116865416832086569659442371,309522645611292308568745156,2228535090779487476296339301574,309518217708024505115256008,3763492480381246611295070233801,3763488851832612105955277448394,10304702164988674333771660383986891,2387025266911683102404143883468,18199259295180862886298241711057086235334223055,309522645737445878182716625,631635859755516942799583328910709858903250,32322569069099636368595,5709682301696517132684382194459074923416298709,3451282950234256558471637808348438659444444085240249918429582981506262,307088411101351451642340567,307103760629918017554523353,308312981777786339131892954,291385954105731089848116445,3773394791769709966293831427299,309522645665377289028510948,2535609513290770771524779255013,6277847120962875442865721669440832954298025132798208550120,31073909377149227682027411645867241,309521760077484977357628651,309521760077484977357628652,2535609513438380717723344643335,84416120086088964778120943507185509647,766338759080059005991741702860625852341241299487597952,6277847116210720423747976677608728980793005103750286058881,297422760703314519340656003,6277847120230741977997961311704215323406673179782210299271,1822452069906255648387078727049,421299188653453252799937071591271242117716974581449944933896463755,225993748123297664182642430146966758808,2297839181240535336186712073625,10385851605610567035968202602882459,76335834949420807997606222400436150094160173386331595302413733,51428123596963097501884532579749677920515425303404101263336907,93547211611204230961277114066384974097164770125265,51428123596963097501884532579749697732391757147947016348149208,231611678267646818322432252495288208877303572480291804735468715708335359043071]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2540989516488095638461008947260948976581852892588055856304488579272029058937667675379578607842353483128527841082637323674882706082198613140435241629697344279866755191431065148812566107110464707304961747919964630258355617485152374203723093738172541968709329897944182962687204738871442615934466654371362097201349862888476449289436140025408437754713271529372293700118571260252875147030162390560701239373611751383183669224093629315391204578155686849266114858490137707432884330194002358621251006464713110113768814784350738624809308401951887651509919056522981605101057803620861812225501986598138240920624636502256981441729654229562245763813249396596301725627065918534563430276674325093865308345364676198819844291971650196912849977848933291463784102284351757561007415222400369359971982824731638734629685792233238853041468609829414426625912240509473548466618119324537179075740295906745447590185563718177590766205310028933912367565509855695413549167549605523563754222458508871995669909129444294975966483680915344867482069406707663183709684102301563508561157231593992663347200527951745407133855386543893953753148477850098745195399060226471887302563669002294956424114327167793556003830353426245732207151000176800939487153057118778319416575523718071480576947043191716775844711831456229531087941068890027724209593696394177390594927183524957637955234119174594448950579039394852725762853464261948611834371937894829049072330971660345916455072427036448538053418423950522675541646598525298964817018342403039132830233898836891610948165586721570509421106052853622192480891990211682156999213978521848668520188273670985968778332399887159454858890646556497357135959134619525576321451342663791654226829571290080338350638493481563653267639284127300515209577328593554533187822693666594076961990875170350190908736725660368709851764396865103295778987027109046232445368666765256304471541403835081561041753545673754173432863550489089169564349504617852603654150057823139699997258519513470090596666164080177908581901936077679697747767357082446498236631621344895362222712156624088843469530357307177740574051502075165375418562127701927387424095102341614226663030498212169281848859255252480266401375891680478209794690750412278775659903403466292479607777968770324922200220821736877876268076927620129906528647103383841405764467455062033464291959444712421622888168494894103982437375932188780449795417562882896832886302661899482832319262896077240902886239500026213305566860086115023861207793541502464336338421350078027583018794073910894243913683004369535920316096188122972284688582798166557861751308368190164096867594719926116230959524249862457520953690996493265791544394926890547763528853519418437633579930523051299914104889734327531468874764778575483625206705285265904658022385929916635072100684397018302652589093144783019399780701434008335276059802618093167110413749799996526933224902611975513761407836554947203423644759556629839318896028977718915131442894370809156595950208160409289267155730011873011884063675681715618615429132256906614108367615448748357842191686929339737012330459112388278955409780130729406161975989120377200744473308465677098461463851478274363139064644511723832568836149402790260014880201160674314300770869197752418010407049816090518053091161831419627979988)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1355845140529606680952472286009100484781800,279289021235262444668561139,93547211801765015379851282087478741659508710745848,421300393955117050413429612230440263800613743629010404406340265729,77050193666,85080734143383198392956350007671039747,2525699947904541684425098733316,272041074794409176534132485,3842681952546502449131768653574,151133585647605209121990407,3119741889989765757008771229448,380830377106427428381632265,309521760077504764539873035,309520579323646692833011494,3763492480380958365525756192563,373574017328762976316270388,10324027474848199497684398499397345489719334343210611550020,2535534551181848309877808080724,379621155166033342781302635,11419032459223624905830636812977044125584303987,2535573237251068067155528165237,2535534551181866324276317562818,93544713905959935228564586443314556454616774846443,6277847119133723698409782513996222683247078250270549190655]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2903235637438918240213110153036251367966842560453888819035036663663414176565329766553285064425351868911886493819343714589069076331481600358651506775384439781407164020125923900601681825708599075282865504741486046404541560255084881112534398408942183574210806272479619949853747288310642034700018669662210899029106799003869622054325635079689465479891246928192041413882982772771138475438960766017490897419617974775278583487965317513196939287999345979173304908489540299978375009890983456457637773308087972744889603789151525786302276320406905629153390833559966627062209281907101813613795359876393884442121703014786291798381364480158945850299622209754561250667098295897950752771720587249947249754984645972434566477546720095777010778197294849677416702595616552114225558551727770939564699888897781352790352249772384894944257074612757320680656192145225091434372494887828214146133993362554312105755101774148865319006289185970397880901822246390867354425379616534237295301955635712977289251164276966190982383592878593013183734213266942413534234541775420773598900589102268982013347444541224893072337056446716549099467525240310394438261391930886987476290921206913874190571133884748820391858844226355827772907202262464822193209929516298957698151512997601204238749779495082162016860049508340529632397550778651671151757422157465766799975026661399382831497667950918251841364423034134199665974484884140896444199408424329317208383068869595555253549698401230517673208183468775019951622372006525341352247397197579502070252718866176466639475728394242604354980911409053912793447724597865982562998687572328644212410868842200443635209487999694720346824130121059929636748330740164869529028616739431999786997767638016701106555607286261800463035751759532989603398072755866402021205326734682816981660372739513895770946449622554409741249586047979305799723072508393296224819572752861753631510493830296939249363415397007029568386414458370746894610589166327078326580017205001468528715895270030564905759238239601844681070173326714830795447968869819857923884702792830531643675638468981207976706497695598190427313250722049917392844111734803362180628397008020788648931810218136267464618435129836460721431629460055215595657423854644220888804100466323942050388625428572420216357273898007527243224467052947297734081818013595704368561809322336716467782399432805802418721145072445068480492527288550151963382615170771373855201803707376491016208489138724803026957468189316435452270164147963693955970535207136879217903277893501975628152739803780373523594152141421062064583697040613384263607943012125739609972635911217332177277091109000918428874224570098131977253939703430525235272000743317265623666073634752999857715298611461917575321596463706579001219538707253597981147934324325799120190803440243113185641836543032068836575457336351695994216279974720825093215768706429349043732308261893066481058839319316834987561583101)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2535602259293131190792571594762,459410260377623521054337036,11419032459223868433409678636074011777160292502,2387020430027470696815352227991,421298786796354517039714611124238662232020154686807964576977954968,17039707665120274088873382851348301961787222172,6277856096043583016072157436810205844068242035880716839070,309521759915375181712631968,301050571432061099081246881,3723878398533872686337485449379,3109815400085126236027799546020,2466271568626570575566047324325,295010370147117773816506535,187009079671652464341149442855784747651420746131882580187146525365654038959945093356857513,19797969284462789789188843414661290,28272411108421215276693918298632485636801502096337948206265240861808928941,233349692191672781339011248,3783299521305104727055732287666,2436499347153718307328715696307,6277853102522497388678584513578294103095244365044779493558,28272154982345256440962753148549656052473738648396831325808119985651984567,78947109103706331393962292755669124243004780532132358029191352,78143640081576836256191311709498542941743679035240961611540665,80554047147965321669504254848010286845526983525915150864492730,81960117936691938160603471678809269632923808471330105421375675,79549710870303452747290528540297525729140503980655916168423612,78143640081576836256191311709499008451933576361095972437534909,78947109103706331393962292755669589753194677857987368855185598,82160985192224311945046216940351449448049186519697943699794111,79750578125835826531733273801839705544265882029023754446842048,15542781572686890725717552579572260381560548920501459940739761088801807092419548883137,1897312203697130215541693430186425395868446445744820761397181702993186312354474179,45169180346472129312871225360525324648907816372028022919013548155606345924,28272154982345256440962753148728083792133791092144437154690965666885937350,45169180346472129312871225360525324648911142697110169327570954339848759496,28272154982345256440962753148728149134324419371617758677031487934084360396,28272154982345256440962753149575615571469370768597757899401350398947305677,231605493615372340764366873802054282717786457364078572096931342684128264005840,56377825827973983316177,421296174344935325684099896872976426352938908164388605052672551122,308303093241988962637883603,51426750328291116131579552968305179006010373148170693951367383,2525685431496448285460955179225,28272154982345256440962753149397171489615642938312403138986548193279551711,2139382853850607218198875580643,2228553225847157128277437032676,766318296317623789393050485891333471851963982292625644,233349840089919732853713133,3723877189608089100496201885934,2466273990020326920764349262063,19960198792695831695346800077252848,31732093114755835898100,2386991416988733892787251751158,25475914821029053948445597155961079,309522645683327902709426426,3451251678215505441073045276925311799401070999538326675344623278663932,309522645737393088470427901,302264220284781517737896190,513810151120622790387411200,27156904261108635740418,29856974723800339790458168908753155,6277859094680280881149413517741933919509471566384176998661,6277847120231277195882725965391312392380718581160579868939,766340952269423973754755574189935842211716254687209744,16415341244740042831715561625322480507848960273,309522645611279106643568914,37192960000856573126932,37193104151254522702102,4248764971648702724182182471960,421292558734335743321979822998744198474568462531345308941282617631,421287938689363817967066837485494520222337333425627652706746673441,28558900509164714169720502517016867,28558900509164714169729298610039077,10142324030199653918863712181594413,3451256618947463333651965008096067957561668887621607926909046518884658,28272154982345256440962753147746682206726585674718452396605381617905707316,2535609513438434760912161188149,28272909954654937055609944461665391885331019863392027162209321877765531958,6277865080991121192999622764618905527490537067339750746427,28272154982345256440962753149575680912995465912371206375667208837744765267,231611346929903924545651035136782709175547440493234356577654800514789540276571,37635645818847963883871,51427804804960774147532344943589492719047184127595914152290656,304682955638128525574449505,3763492480381408787072150284644,51428123573018586853943159385703618025497959116098401339877734,15542781572686890725717552580111785623681722163036835668510223743917688373716109699483,696981374021653717518250292483452143020445,3451190793944258251959296648135044443333656688416716543988922383247778,6277865080988846495206647237302692729639030619652457146791,6277865080990273764681413581293442639521878283472428509618,421298584752004709517743378482153873945508665042355009474308516278,6277865080988846495207312987283897345407531403868823267776,6277865077701895080686882015335151765910241489246580287937,3451292826878363533911798341293574151791664024437084354130674005223876,28272154982345256440962753148014291149108953152419299457920287964089428422,3451282942802094543987846221339780389060665671519773713362026902235591,169108600464727334672267779732465692184072071368153006234283335740479087717524960492857808,20771653682734361600893746494286289,6277847101595525611800946862298692562338080792083518892500,3050424501049752415786249103829,6277847117308452327182508373969081057323431801886636157400,3451269778765611439444712673438261190040736232831708562498122025445850,4080405130438466102257659029979,4107749086650345951,270831410996936424983112160,309521760167611957566515681,766338757518990508541067146223602741291343943845718501,257527470606111626542819814,31436548886215157983720,252573441568105699873661650736127027690,3783299521305122723869572934124,51428270734498704054327870905798982196642088455551902889191922,18700085399876339437815362546606537948012616561093180238429745680640327658373162150387,127326466643451008825078190735672827267613547682418887976597635037508713789650269594921463,18700085399876339437815362546606549918076223244664204158846728487172238680672287533562,3763492480381156550302202997243,20122368936631224314107737525561852,51427657673411478836814270400338371104738725312297828177324543]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2978552562608597978257500654802299821413533353827473705837604826320414346145712054815048642735920669245312700647661529439330499106107579279885814597774313718686129986923786726759489370928585134215575465552493608901593850393594258472367428779008936208101358662130895713335190744415025455765720245911409516354983114418856824241160833932786524274678965722915809857376090161723859500102582446055997193985487010413601425840569712596966858772409031369565341747794489869429941689076877721902364686191487864114425606769927977826035438131898074710264945216371051470248157661563044234561363606431132819300168519643864882694808442090515091675712680918202387207415614473319745677062115215059103593761114556288793454874632822493737764339944899611817779522815573302360561088003779428176635584577438942959493362924631560917072099236684020367144327197212497246660125215842357175331029014450399892786137926577352186183390344713465943677299987282273293283478108145471537641447686796579071065519530238371946235107780901848618870182122679726598982720622503546476476528285675577467551772745088518884757321339402996169864232045100794987123514272969651450261495831261255574343876337042049927971630590447017250786010710762060470064416403502855502805955623973179466033835638782659175100818027312042793602930608588151983934228824878637607870665715279009902311497339209834289410145958987668910517222264642684180325397354287569542488657043269361171029987900156766956451509228317226812310095257316288602812014574471106504569275811437048942063099765839841047504604806371834393044925539312649009643718293085483333471507554669361142594017323103789086799924613059871021083635021964781641219365944504534887951769705234075597487684678352276932659387839113983103981873213208864971228340881835232163567337188998404620242682490507061173783382443083558339963335807804078560370184720397392645036522469431128688780823379749994056301293988718652561428147611622676182967987219223538166531641914729077196616573181622879484463284967885757900778809540847480227362751514510614650763529408413678805140849239082424501582364139913180335767666953497749155287123292181648627501952183591574577170099098149963490972238656442497597573210810107504785791576990798730427492450887837657025800769975136280511311122538340294668020014618179049624225442310372888033359477588239173309843762710770529733818431750407947314152091478018390608181080632220299784268974814927220442429375039850661924092908469676159715970964086379526102485100906548822206872894078377824910354141337991825658719941469751564545257254476250096593429245246430619300049563100742753460992023425264822477532138429597835592150988667551288693387286769095570926155155545900005865517054605043372388207522581243242421660475096609911279774614299871514737691649152824616978997829894409543778478236875202311893268307699085154233870435773176202668116239489171832912586650165636554529779619698276367801584162958892820803660324266135313453165165407071384123799595371028773734581801442925977302143255009550436430931664929997414387279662025958463136182246088750353601137858344841846044001070887789376423374309672256979479104212230958170293394517064384626611610638806433941881925596779907786899201334963784271857975269657680853647319805979467085493655989852467533324146277343840998068822669954975532177350915360241194735191624650330765308)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37783526016212301490693,766340952269146300684405249671533111995754011071785478,51428246148703092847803057832095513973121301318032130689116683,51428074560101869755753745465827698781978491630932247457475084,15416374529937692332867158392154638,6277700436983216181031299367247998232511173975729971309071,2387020434898185766802401929744,276877515942624056627046937,2282725268539592216530195623365057363046413970295923200776685388907559038698596890,51428123573018585426673685285109539141053944656737494581553691,6277847115846995291342002517011670832972318692619106822684,35126762546024131373597,31731696813386354174494,309521760077484979773549087,766333278315266993073938188689039756383612816074385952,28485069849815329581601,287751354254497071139170850,301054999191141112865401379,461828407164722774384028196,309513495017302269079628325,454574852247034997724981798,766340952269423973754755574182680515992266237803932199,2812717047605735539791866276392,6277796225627582333710188204656602744037174003466117753385,1257898212318317783456016443948,6277679483433974137155706743555447463271239408053526473261,93544713905959935228643858141031917785750842026542,10142205125085246017967721440160304,10142413177600879592782470374500913,10385851615280202633383372511423026,5513815960262711097762600752017251542839185352006976791044307984525875,10385831787685474004658636735687220,7302192384999163925776390898788917,3783299521305104720459468745270,83085918455395565346629861907813149240,85080896432375420562882314982115387961,165508440006055502898292060618570377787,421299187353771306639096744834216462988640525717504827142654306877,3451190793743317436640961077829062611449641835006250724218895495014974,34125685129326290682514073944175459235742449475512467192161400628346825281,766329988865994779853578831111127032301459427514821187,1257898212762012445133373876805,51427731200269808331975594841485276674038780228578232468154951,6277838122129510484900226868393419230772778127354714565193,231605493615372340764366873802420282716776760861826473285572989369916282055243,278652986882274440494408645430304675459762045305945314988981291231655447702093,51428123608940470222490089486502436607623300385466653330549329,85080734004689179900673186410368117332,3451250032710948119867003121956133229977962099879453024667197116951127,253902020031534747482136755035143055967,34156786144698122583623128519912032,37488107697127642933858,10884026937243897532069148304969246812118624869,2268149173217337386396398955110,37488107906035926084203,6277865076605768988804310456697535431502088290277501872753,766338757518985060034295241563716484299430538270648948,6277847115846772283890017210849594626723136689600653077115,6277847119135150967884548776807885500334773483826501298812,3451190793743317436640961077638480555488516283718960467463598822861437,4468072241212074624,308312391463996776758848130,6277865080988846495207312987214560613654133999409334495876,37488252056408374028935,37488252021224001940106,1267801731894731082500184091278,301051014171944261736049296,3451291179967588421155256809061520002408856403334996679032806516894353,36602375751213432482450,4209150892753042071183293950611,270821817014423907131370132,309522645665322302977321623,766340221518501862463752507047371291970097152301378200,93547211611204230961336535188270672350359928089241,79097828780239495008063209820724013722,766338759124660496388802949143705110990572418709760669,421300393955060164385199781496154940507570139480195903674515892894,168830454290045789511518027702634719903,2535592580064181916615486483104,766340951912508604738721638625216453311469541242874530,164844231250270890557362369942523751077,25477222246514202538200337923615399,3723878398533872721526152506025,28272734691963933681780244871400233723943127261153751261626347278730439340,2525657627235740884918936087245,276868955662447781113244369,766338392143575727308565690642508305462862804910779125,28272896387461424929028538911395688888977022838069672414372265890468506359,421295170523588140360450947011594352409801322212641069203432319777,3712417669019908186283618005629930835909545276516595231883597991832287836288760686061124434387841435862338567507792407358,421298987369242185635767107411448640517006213301314312179075689284,1101550599175946048341196533011340173444645951165180809,6277847119133723698410448263927966530535822427998381321101,766334373014073067325540630509214202028614773275798418,309522645665344290794285971,3451190793743268396786211532681171109661387439051291464370513822264212,51427633057697468772116404977561034464578660818960843151944600,2535534551182010454859167214489,10304702140810157473084920944831386,10142205174656370341023099225156508,10385851615281973592885236000533412,154206675261193696308501428277889608613,28272909954654334453843347340312063649546391927407618117659731962942106542,6277862084547166487424709565617023592174028712091944659887,2297896001934756937470709083056,20771713123199060304879221811948465,36602375751213969746866,2367221859996695764190116359092,10884026937243897532080031589239174628882164663,164843095772086630362388716330688981944,259947093583189105867467705,20771396152520121184184271115103162,251482546468226288100486076,166173459780896683451999504693614685117,222469359995307095705201598,421299791108115241581786830284181461715938061320182332944788401087,2297839181240535336194228267968,70455412472758985807693058785398696897,231612340794857835720411745638960384561715101407453145910647885810193141246923,309521760131525973862296525,298640689669089370341256142,2297893584083135722607916264400,51428099044096946444106938491988990809288094756381645730130905,51428099059071858264685512957991425394151744463983632606211035,275661653282441019546446812,51428123608937180416536620854342399432305674289311520724003815,270825063785559854794877928,290175256407680137651760105,379621155166037741365799914,20771574454571847336573745136380910,3451291181373806212705756141673900536786686555687648444160885856316401,28272909941490900621560224778279860158605281420675014578218968233796873207,85080734054267234994841383487504133112,2109692848188682590625582427130,421297580930654528845864259954732864153712362466610628700480646140,28272653800602588187034965342287989952158827734981982839376984130905877501,631635859755516942799583274860913502071807]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5005472207148905727536670199315170394846168761202377892863621082326167659213929858694190646630370112983239935710660904391081123048220542930867518042641595827404566628001745957149333546653668806291986575207531514798482057602656177911165890366186606751813980485810978717428469810782095628006682173823285866745560767801793090487057964877834008754300360064451450624816710141020302007682826119112755437476285482301122252911175684442961081159184955640228955144420724370801620625575401774912976771695911435356191362988980171543274635134213554826516992634217027595357689081536846587942346187879581794051696467881179471478006441594736147540450957869884888062195206885366769290689278007056076406244078000341795664178550807057499554676763741607926383565464538580031277116074447971299178666499833500280129118867937986511697319358848049500490334822455076562909002640113037165621739120051646323430898698137098468016187731022345960556899345419346833048606319853031357049524417007285427569106315288524490952827719811764700642012172051496942256817322651322464083374194098299034908168571928665546263208911403011891979348201833123346855051406614525147028767810826925163673607388243460834032755584822650910902259183223305018897123172706006800440889335612615794226801776590464269333456280257601996827133086165694001748011140955646426794539623661187562100084395825036455305419653315149147283862964068899979477739438675075255759470548218927136596329003328342788802193799059379900913030112290945446985067688746663709926609055317943991659602980971297738436264469451659997108894492059761348930489012425849537468151824068351847382854759445075529046323399442860051655409875871822762652152642844200179481721689029729184990983419614918010149946228267685026837970302294540374280839388992455123177425965815892809250627077269548222237491857441254849607502140379886635454938311895452018355479255384716924503957551394187109193257793606787119548422566107166304041045416272524924639418501799529942311406462668173192795240974866903889828581901623156952666221184629802856301860299189097939434791884719719871524346683229602842341614903789331330822029838614779068328513169008682448219853761113772553424478923388848806781712967592394870498158056704832118681741638515137044654922104579163809183957385682689624496614224088922072276376516916234212417343251156882879088502090733389827578533958511175974484881714550969600887833414376390838198770170056422530824278667261509536762011374302666262456311040246328223846986781725584619167644933010507773737734809192291849783626312770112108500041008418141636732323807832864185526570338361942535296416588898207388215656545512058556308371699553446065107858887469918837075918297980542856980796196802869675743221352766971736153308673630819982843609703876594303103861115328913679533625980955986038543256995872271770910993875681878749065477257612525904656979697038044005649570069938970957288118804537651149188427355940796086258228218831221685413674831605595705741472852701518816697901077118753054161062461344237154297477689339761674587008547955442269818055105671391023047745081837024814539858617971500271251478471147788552582415380159822456162118049604778420108696802080568184464897516986093114305304566369971436226893798018584510532433916227097285752378562765993134779932193062591918162536311415935884746881849441869500242133356334289846867647667341520589044787940283574548324713270024146609233784459003995026)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [81756933848534357692519516704634186753,2139382855178826843498389613572,766338759436870929168231673125205165456556395295058959,28272653800599575178201979735521348773235688055102253708763641394339687458,696981373615975810048128034555024592481338,1238062155109366094078000540737,51428123561032444945080432884735581325304837286687396184108108,24340010752750362510993420037794893,6277865080988846495207312987273993825093248361669630274732,299847252864026972618665165,2535592580064181918811824893138,6277847113287717149086836591162756890795521669435753934172,6277847120231277195882726046659612180645216740458353831261,1257898212318335824243342093664,204710523389291458094909532870942698850,307103759260823715799805292,299849023751484437014687086,299839283870492571018407279,6277679483434107968858793337639910788241349616246971608457,272040779574323240392764890,2535592584786602444881293979101,766318296317640132251583199797522334753054941095833056,85080896363065285325252525538802052578,2416739461273719729719708134883,2297839181092961383599183146469,1257883703437594990024479649257,6277847114383843377084348029834279625885335514415078223338,29856974723800339592255804840259051,307104350853677382245068269,28272950399513057901166966784260143999275767029906811985913660654042394111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1929718458864150367952507010685527750840275428286563901365655089674998901496780007256249978839051963075217265179322035026928094053788113154523853138776672085921715688119900516684421285347854400011913750168613115527562291683412889814264229014958785601315068294599008637384504540928089595648336823891496752696020663055445542627869406851360721223212384300998169209991791548358028641886319930559898578316660159706860343659250493073833693182972287322743129139210629416034078099271812212923190175002640370710865091900078187531954534699075978528386297373927636576930843655512620928735244348570797412458631707569629560524148199223813731437916358056216359633511836153110533339303989864959927602216334143855900719013430268159349449069816860182796829502631790440223161096200857273922847478846854671979439548908389508171035604205826731676821064423850715979268133365960896813399661825739531443949511120825689858570942124066950110221766915712778102522035590204637319087566566638080756672228814557835963974979639667673498071628348062665200954219877742747725308133989654915507092358664546783577663832668665669962794560659182422624698011598991005211201912143590550471003653119714130920523990573360400480599381514040238406466611868287665609149949350742513560614935340729049913486461724556118736519491541131690508041983126943207427987843237908716969204658943993710844926210709059891876698636139453027018536179439722215272112971427680997405675385068119214519350431551351512893432681369789985321687707759663946237404670565461618688402103507696426820068084451962625391437268102270153900079343637532269336556343061184744662197245906196476547811254799492360418165450675883834622955383425543546128832116757589771912834364673034848800778474671146151352930985947692682782503982605724699296162038244062684524156715490657317702699749422875510290689362576093720473322519171276525428216025605025163611284330415876872683134472510699424848181324690923838143698580629683828296892806588271508763769325993647272089560190473002451932920398513335312131244966710268604094296015891258900187484002930118190697655335310941771288677681922003713620372575247948998348534878907437139077520176486692130346352117353621635999723669260935229246832914623667106082831650007513526924123525697613689977246705692791095311819894264276395338881155871626684984653244161407779150421393034803105757014449428054679925856728538899233426825763284812764996859564502768030030030095418336036001058405747635947785385675214427748232035093870179573780782063842900049603486231186926141339543985549780658583940843850917253908606597356604908710306680174841455323528078822970333868823724353450284734024242754020077013040134700025795628221363456512871560381223221415096858543483162250379517880223747652230687565101676823836749878784899961393747603818117131475571864413331174912745914813750078433216279035413859761557090855216823091505389446736805556227712096113174571913954058874830645272095701364102415012)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428123576006990899606048361356611837284991535112394506677802,3783299521305122776650426035756,2287990063768834666013166677549,766338392143575727974315602510392320332055381164863027,766329988509161075282535931322604201704692359552740921,304671740017731695132978751,3451258265255759405182526400092757557896021734819253907377653103898184,309522350517465499452091977,84415389364680805607074517873792265803,6277679483433974082705875738358798158329345187889455574604,37634672962157171813966,93544713905961930206492089819032299174334280674898,252572792570507286845427869371210313301,2297893587181972508024955383385,1881881656486462648809960189530,1822452069906255648382513884764,1263279692931679371526087973231215791353437,291384920277302867188100704,77104392404992857814493172601720221281,3724005336778148101696511553122,2060145021258005580073203576420,766340221518327635232946078489966558179526534881521253,199392961962955412395102782254962552422,25475964284228668315058909844975207,301058836564314606005333608,1531978380670176987882696235874588652858533437089605512845081672436721409549466852347644948074,10421538441719040612388050029858603770456521618486660836976,37488324114027913457266,51428270752457271333832784569396780067375890828605419882458739,10385831787681637027841510403780212,280497946928776286155484789,276877220794718876200480374,297423793991242609478184567,1350402616338675437877422097699664854396541,3723878398533656460770491018878,29856974723799454148540266781781632,85080734143412216007620714575462936193,153839996592409789435990888386031897912509190680195,189001529921118800358483069658338525797076726261629446252976410948598597168205515322502797,2466271569954772120498770587280,308304569089632041884659345,309522645737386494085803666,253228318989209752806616308317693292182,1822468994867730253194719407767,2139393737577238715814478753438,279289906697023172663291552,279290349526967332749225634,2287946543324916370087401500328,3109856503562993133414639054512,166173459780907564964967657078699667125,2495990595001978371718526414519,2535609509748077029896919756472,2476169045935357260093256707769,421300393955060173519897241581296321124012409489463825654672174779,3451292823865109597431952401544577217034827112861043246900807976005310,297431910666723633908625087,51428270743477439363270272318682405579696600988716817720979152,3773522938349311086921941266130,6277847110000275118172037864256402359122461866427185278675,259947536305046874896707284,3060294170850177880286506004181,1897355630921327619670294417754187222813995322177136007308150382696796197001539289,231612009672812625071987958875715406263435101370149728514255272121840224874219,18824057038719933631408865756589804,28272977344649984075909708973884579814075826610856956405336229609838391021,3451291179766622969160592966981881531207613075093010207352428751662830,6277862084546541826997705534188621617993274447568544640759,2268149173217463502580470623993,3773396000990821726650061565690,1897312203697130215541693430180446028053007076762101422605426946012725134963715855,2060145019929785963570591346448,309521760077513567076331282,33832327020622881016240913838124819,3763488853013203726672420581140,28272154982345256440962753149575680905019773419108052711517583320042123030,3451291181574771691636990884603887648411518611295301777564772691521315,19960000754931576289883107172822823,421300393930573169209241168880273499260936511838563619560119250734,85080734143383199721572292067951685423,85080896155065975120181635654026571570,766340952447857157932354234392043332142047671308693299,20609146729635817703698870047780661,379621450331966111025311545,696982703574049205384822085774369082191680,51428123608937545791945953580072039499705563044584019375599426,93545026138174774960238954126937103684334763028317,6277844108440172374454629157235164714119217475575522701226,51428270740484649831636825140832641413282883215866207632011229,766340951555718459633714608422306616923971390312722405,1897331202162000381003571109152055925127807669009426286974074069632275012389744639]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 110402401166647534045956397575991464718364836890353072479546071442572201495722173063665382267520736058993444767896665675408062886317217559155409083140468151215826361107017855704000821986877721059075875231832025864417750176890447523000440253377606800108989928066617082449436108304890185447610745265399187945783187916090708731879599474001989454325244755734671363483079016849826953427018404549762382458383556425598394959616886366744116762632050479945288791448682969062328370334056391548560374316809803979934976752198253479686486663153807576992610225919671770598255673317775054988289333387704283246729043013754171546219440001805075616533902455834598105608425834064477657406037654449605473764933598644083159258711792584040752505205195878965912836883186952022665050839140537651248508024826024151867292546793152978867097190499569488122832018505651201557525892605382221230589436135347662501302656208481862314631386189855715846829596207970469365153356032783008381744521013432043152169095232941486910647816669121576505755092499410842723612715101744959348948751596168345433426161570444181694435971192702773809713138751689264508141928097791904343242993705833648317237026166528115618604850942920646720659155081156265512876839588792137495907230243613106926282621615992780522633897329575044278962947689031652411732950271684410988226298103854579078053921058998086867897220517857867350940777654546370147431081728940683157064496452372319670595368197219461243033103718237616239420586570829135900595733065945336448804119706842459801182187908926211227225704394505060546555987360844871266327132118654483027635754506017106787373996312964516026283669725635206628231031568842504184584639521978585282639840942500707067477333590413579102693468248663136190147491278744276502716402186622400940452837471948112466678235670839697008180121647017749489755595252722851541792180581354683966570154217912102898354038583824444703913915479725394579326959236810170219833923892498274501133357440147651304851286290345411881133441063834462302034571174367202948396164092446677208383703024292208880693371890438574526864441204776903462666898925175785465740571786046886518969313566999644196534569604504557544985546457492363716093918095478546876437043208064203011652060879498622461491813810656597629732438045705708931096174329961052709585191771949722295911019979281176246940306243014845806579386454156095960934215174201295395570890335654191959492106608027107438463508497681375294633534093778204133926953792967233016765981470931458150227962260051686886248532781290723638183739336615197116969248339529475477025651557176231950508973427207536592439249234334776942300250203027398798079758237221989791102219504345307178574413347037859319598033097545155925763944811895202811496597651048437965584390259392619275528087515350718844977024166617962241111081048852509842133614946079638217994463317709001487214917829486094391488131512719722694362659773861916595588256003257053840843569838981875919893452492845754876490989747953446487950348773686351957127890072923855769978318109081837370503660769915656974355945137353941362541778325285563358663935804051125115033301029531033439986829620535195903824)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51428270716535386002624269701771762736085288583640605720490064,37488324114002411827284,6277844125612995035389875281226292835281436749644017610837,11330085394030186550084411703238456225469739103,236623192436021264718125644604373086306,766318296317623789392807096967624956109192281408647270,3773316200227051678304953643111,83086567542028948170751430060726693996,696981374102832873534429055931778861936786,2535609505025548417440689434849,93544713905961930206492087395867997643049338646925,6277832150068578745971363520232771139615339757810338738577,6277679483434107968858792850743230802092804375162061566372,28272154982345256465524594383972563224359953998613349377276673060342313404,421287938689369804643461013633336385135634203519666429157108330998,315253480423096538332418705406899636192676112939865776408569043686430596836216652630698192401157419067122600349151743]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 8145037300437053057750215759750519232173118363809550389400348888476392914167168727313399135304893180749774396148563748764386534909556914677701608544965575292268960257980067005055111423090044684489811117981942894605303091789459968884647210039443560775258426489956902868745335939391428199053631204823872764533024255103508451241209423601344175848318977939721427034925746732279093430293199792923441528810294512982944800294169746527743338443902256200409702348462665598225754483550735227078808890851497881225267506513256675217557696470342288509907623467851556945827475158488854968435650710716436802866795853111776496209608984287020659666271768206757728316481330920641173789143554197105011885761588068553785741661605587338988524730878026583896220081285633545970807012684423172493498643515318139014834156212984352130665371479614412013231103977728869078991434577023956184450490861679619237252894970427734058567291457502484925284941942057637942597359396370951633955835681206985364345321532856313232570267701944182696905311416834701152808438098257930355366343849020885391852253165693654559478046279608647177290002879058846861888925466435039581731060633488767223411386933175370615807320032437358293201661590354476127804218639635798471741143927966673100521860771704354958412368963959231785494518573431348558394124104847404266397383838866384697465935431574951374285111900465009545844073593261476107833226534273276017540268658494733151867820925236466771808606686645275111773491534662020018596899181856306276618499706843346176544012448765928773133245552642263987212968457207371016851370817220993606736690917186480918032330499704817094106500915307337853957717510480399468240861229604913204386487662256461455317534368882547407708346200450337708465176483430991007723058426593136406332081505425510526175589676273258054922536696655158097661873517878919380852456680412358728367144533318240082050370031835985545427783071891293213852521105275328286005049606019132728382076689017377839507627285377271711010547417179427129182490998635697008040771907584820007004628239850132458979338889297296514408190284677367027942733490101521097988361703579370421902879031998682161888970694119459418423569440385680272274797813499941168714269617661168099649671431496599381481645193205768478573033453075063133494823633652119946651499367024338245736436301547358733878588280017550898326029486246511045175199714094526031906845290131352562745207800467483299326196426171676317281035951621298900616108139265947235265998131293592913100301021982403922306043988512005791601119485878615024993573690025134373588951321299967158230689713522920903596582156198533260894389865706952872083362680369529711407291514013313550694806656972633800998317198111158256202670030962564890538754294090302200592188159919980980715565650064184801960501396924337032320280328409)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [308312242935166704253448949,11419032459223868433409678636074011777160164225,3723878398533530386368936194946,28558900489821458225924685060420487,56375537992777484186508,3109852876785516261938224771982,372367009952535209028400016,163510703383652418382148116492952482725,766340949771441058383650454741342281096558862925214696,766318296317640132251583179946953588279015969601795058,34015257247016609268060453017446185352293179999857840183997700603395879935]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1124685910846275592465031391844748456765996514872461622095518129419841060975177931545659019496727244824019457681643637935852269219552317758198652494154777845593846221315882154781940958800451420470882897747170255035721090232038562381328321659980375075571785989904054196225059002738438293878009736852220075201555138580781460089241741649067084141017237606947160520639740346840930214630688865539300087125434866856467221309061405794845989884934816106032443951687663576558556254583928247824510669865170754187428003847875765114397316191707098392315188554210037430424735243947643951875256464245433934861914073491338854143498718610696830792375970900324665726995138638872125792342570464815767877884479913301117314882856489954459756288141778134203825657543174574143522755965512382323280861503413309631754679767938307116751044663769400869121642433321327784428264980419803763416343852575642007734071341883028548513871471111743812142791922689605190937461873356699255608825834478215134870448291347017655129510949321521449856897910036022471371763114747242480994632100994386107326722021085259471429515487998547457705110743844092485925206691355409073622618400397814765583902191502517679004103875178912245128553498373374060529997805984803753952233685506797291691292408935130650072600201290670646637932573138734072091723876950686372193023719351951845511589068361158262107005107610503622691173918640284747412458196819888643995368346220990070508930907437198863060252261458249870846989326029999769337865030608538333284950937357995898168993181652575758591274943018838105554563149281396884325821510239487993525604753495351205205893082833044431133685186826622137036356088751784503326333375958363187153145165086076467752823685759847349829656947541962600174334338309113350663513198902116272091942775608956182101149670022331157351174553232519550606692112167220470346439598480758861562872391944257763693125511695495637508167362431649120082355742144539441979995665502262657173678518502852525375274678843416714031782973425677324804941848284761903765282237702674089277622765134213305781190483439327699091469918595139159194492385778566532540112318163317122236954528255810115686361873902918683135747459072953042998379235972790719764071568351575378132123296703013920135357265589122211754064709675602149009781611760249897341331217917258015297067176950221504325159584800889873107754050804814097216038438310595671885338603067336020444445600548798244517508227950418383292104396642459509555191318266889169498432704756443133476142266833671461728544300717397332135009639515880756377548944092294383200869981984855617677277918223384666829555868821975793701015741524251963192683334690923033308322789252061241538942207937918047977081258095302274942068511213229815673456331877086119085345724468184951189405773972270695943186563529242141712354263752)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20771653702077174606656817006425107,11419032459223868433409678636434312943638066554,37192960029470448072059,304684728561435147316409724,27451890063096927401341,275661653156333624854230398,34535655960183509005695,167502525477800362327216208232658154881,9637098279261026781489537689901016142944919498551313184133,9539018564645609894554603480163396355193320194731562644870,9833257708491860555359406109376255718448118106190814262663,10029417137722694329229274528851495293951316713830315341192,9735177993876443668424471899638635930696518802371063723401,37192960029468032152970,231605493615372340764366873802053881331597466521584565600241907103660438533515,37192905966481294407053,673073237336756725801098724611480901225486493164914159063025890703,421287938689369804277461069047663974003627198225547363017653138833,421287938689369804277461069047666083433656772914912166438427604372,34978377824552023930261,2495990595001978371716375033240,1263279692931679371525645197321452721190297,3451190793743317436640961077605796167813303915370904833569992873227674,163510703383652418382148109888631780763,340173277391804101698401683580871108345806424325688629510269941909465340884388,2466273990020272877568820819365,3109777922941762106782305301926,3451190793743317436640961077758273244413684438871222920125415018476969,28272977344648175363363577585515573503652766311164359685428865905123046827,421287938689369804277461069055641532666757701580403728848364123564,3451190793743317436640961077725596165869529276498495747907921847137709,9539018564645609894554603480163448343873990502990130623919,9931337423107277442294340319113927494880387718269132780976,10004897209068840107495540976417147171987733522603388089777,9710658065222589446690738347204287808732935611144136471986,9637098279261026781489537689901072967919236133279323567540,231605493615372340764366873794380730115779473030583937085397340712401229133238,421287938689369804277461069058300313216495273010070294921717364151,421287938689369804277461069068270496869320314379606581209618625977,421287938689369804277461069058301286910838177082030183473489556922,508512334962580959238321690919629622038341305784724603831780685244,421287938689369804277461069070929520897110861071802711872967718333,5122811154697310930791010327602802088037974995610218134917538841245122,2786652440900392299013576550122868234685372503576912992585258882842592199458305476,2519914514790882686857399042434479179741026034476652834308490042958287230645089734,3451190793743317436640961077845398824166905296767328666819122642597319,3451190793743317436640961077839944999185002702501113198243672256591305,51426750328292212436213509406530492916248355128022437145785803,22828256795856013713519219098606536580004296259427152765468979960341521668215657641421,2816342263238412147141740764056720223979305122220954988174379878490986560132789711,421287938689369804277461069070930494442876774533652358052356863441,287758586387105632583103954,3451190793743317436640961077829054634215437830996726385785535281116627,28272154982345256440962753149664802215387216615789262344099305896498312660,2416744296976998177245586830806,297424236713100378507425239,157523659319403950262781413718586701272,3451190793743317436640961077725600154933027530905446581577201388238297,24339961217017412576773608484189658,3451190793743317436640961077758277232422239864878839773540748113655261,3109834742898240070094595470815,30586943388243852857990029369292256,309513494891214673652790753,256320758936217790817383906,1257893368645937798705734530532,170160738040838450701179124436231828966,46493614582774980989597156449465249720341052862383805881419673188675925479,2786652440900392299013576550122868234685372509558438973617380310909723970719856108,93544713905959935228584437019145751158194437535214,1393961417354591881465143643216617332979187,3451269787604751581791730511981390590479768038599743953168163128391157,6277844108440172358111770137743399020886591295659814860286,51428099077021655329913858303805790906626859207620597168649727]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 12040986539905530162864863846172030590497688088018081314539772165835124150726886526180949084240197786319061052748918042068567417324893435892365234219819255780006607844822144005343408623957077659577798430566065830294947168806889519310357859086200718691200075611427785771691998549727264078670018122844543765793238424771682279703589881697830538411950505563552636666763260254758504923275546341589578401088069935715728366978740586262411212029236653754936866354983662827124519815294843422010517824412911612302702646957219239904313704625803085341058778145217718188037910155017925066582624324170986152250074268948129135853062777496531238471311792652110920627223202189620960921212816662292608054541697622321900527310049307870349365430375495496444881419197247999014938781023717851725596594339646605460132301597059060984061318165441468022220948936811325475767504087551531652464725237309237324037824583176270603895658951001515352454864158193659537332219809243220779749706895104619493043620326487301542118274565618027568666915999331421096660584205331196612557041813806777958595205446591761980950368555418014218027746740735584874774364547149425198690141270079125354465981256198783299201530727407625258538461239259458083562990398801750769514713052983352580717050473290108432567079974220799798019203549450314251796220962078158157159238546411741053565359003893440361611043687625789298295298567888263935507946297898815653072955776227387035459755912408493646739423135423930234127707068807329734343707898620582475182580883868554320590751916092627344951841807951354002953795057725790984744759340130168888463122452606721504832044661224998797171812157158719528437547463999590649906946036797572627274863569075991381368002771142438587784247071531276195472713819422734616316674705342776471703388619177299943786772760187174519529520969436738753288671446269264736773709125303091374727799308051148421334416290188632352150041036141573937947786407932592509209460590078645861076047120451054632391088330664788005514250543233197232061731552377145205374183619237858515948214823101049113811125738451088309443930141443638075742307120134669908778647843549066701257246030738594501258105172051662912312471384393328763049374491251919122973538364663348770433154056173675457473114151215545566173795737941620643052596224417589085254167302112028888808557469337885006782327741968890953287615975536881712884769583119663219868165198569835701299187297240822184599014184320563514735461738711840728279919846657075062638570743105405273966909466592398171611357270871502874010745611718114260180623278539542279574817553602463560440824178931020547078020289286263187134003889610405487361241460325974043137142427180300182309619819881599830211323644213141960926788985673160258218432047953961128090266200177122567783193285897166014829237230243252613297594443910664532511758068197918608156306800758627754149429607157933786928135310560504400688027260062212527230467743646920740596074767426085309637566063907027941577175324788716574164263812073851068017862713039252422436522408352275986721647413375819281987952120911181344037594838671428035623251194341111598333937839712501426940173005246508374304627808400343022205673085)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6277844108440172374454629157235164715447599221664724203014,24340129601038763005572956227253767,3050356800613450082207563691530,295012731564574978445981195,307095643360032216693224974,2535602258554342601146195555856,421287938689369804277461069058299177233190368438007363018646763026,4576211408288331284,37783454024602115388953,766338759659878381153537963976191935705845770493539884,766338759659878381153537963976191935705845770493539895,2139382857244862179753859855928,51427927419571281508140828808430615974879330387231308210681401,297431321127621364546647611,24339961177118580614623372737951292,309521760167592153471825470,421297581494687722249375288136235615614828730585601921204823537216,6277865080990853752839288231920362350662414567504526882369,61873392551091720833701281240566960056263745837322284995884611,2535573237251068084749593392708,766331816322898932928060840566697544648563298609313349,766331816322898932928060840566697544396361719476565574,766331816322898932928060840566698430272422821762610759,766331816322898932928060840566697544720620892647241289,6277856094581590648012011559462083501856092655197533681226,6277790239317188058546674405922386286498900305155764008523,309522645665344293210207826,36749391376205698676307,766340952269146300684405239768012797712711811878794836,276876482852898336198145621,301058836402119036642309718,280504588657459513487668823,93547167009713833899971397783509314438181462390360,766318296317640132252070076665635693228606464913225305,766338758946254534800558013543528931918018776499926618,2971207224918288568648252929627,2535602256783509215467315279452,10385831787681637027841506108290653,34156647478486546852598143961937502,9168649467737186072363105460237920,10385851606819492837555239128577633,10304612958345951031786379854624354,766340586492497781615930841428191868352631576060147299,3451190793743317436640961077829062611368512219561382297257639097972326,6277847120231634007805902455450720737140488159340608796263,28884667045412752040769228589119080,85080734054259980406329507454762235497,164842852383184686497463024529152030314,3451291179766622969160592966981880866106807633124010132888358307149419,41525058275366711633105674265243055217993948281944412782015367169027389036,680641837260637130753822843051913214604916,6277847120231901780086479968986876011181034870929293227644,3050430545678850488929169847941,3763492480380958365525487564427,153552027870888401300797068,28272154982345256440962753881753785392084523548093491557621679339474826963,6277805197420580060152476126227348580782983817172555839188,3763488851832612033385630971615,6277679483434107963404969816150063949212149885742307784448,588077058089870051169119714449497123010310,51427927359699039165749465374518799323674972192165890146875145,3451291181372653764084211060172719617152900147892082959009782424844074,1897361963521537880417994257362310639250970329907241559565795300568194664403220283,87697324476285847331556270661718352877867752208212,51427780177269757495869041260080163300486214702600593234900833,51428098936341892091532322056313858284743324820090409520117656,93547211562161029392378130639611159832523335939993,301058541290275639657805723,1043086266969235593504502550946493658754460085117772426623857737105659051308173502888538847231]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 314578912960258711184362895252569989568903861522989089564897358012025071625475820372769594414006923950548746513355299110279390556184681534524656806298317142848452987040845853230189165002727274398953113812089230759067376092123510409530881877378762535080613350165985319833448062618379311050371453964168266547268597870310865438022412819956711232707256327237723545741179015822400988206875683191408408450116146711561598782014325704288002258381624002280824028796071416270486908425621789391326704762058227619929479116861343952463830163202774262563385616720607082036667257276356843412898894590026577680783109718916556307355738073729999631293091768276643556934955883406002319777610031693797271877860727970867622169894010495078437163785736400949375567296562869819235976311923007269669453227670388592547763972994658189486925485316382044793423354830356041772131637591154445831383177116788850663981853039051013378260077093481524637785210804396129091779668651312169890367015380060039655403743364099923256817686083404329746352920740672848237203927193069312828709032364907763012501942816330683903376714883227284644797339172795290551028225735293997040113949591401004747243456492905233474851600537958466616840354372683817903813492981940355122596271576065581873824150909672061415196028410207987955708787890618183798638074399102648818839904173068725887688371834567858169679847162156771278421878789654861497261513584113394358367540395817682470044401031627776163788934791058777600335541620799914725811390042566947566352514230765143365713497686095397620224627403771077500928113378808625564164199551930979575641817343941776840616083405386912267198255251498010284744887925622377337270274596784954321077602960360949993137822204351259204915639328996063090053303769975726863625215414613934931039905284909586078436294050936622344369380705583478637536214295375372154550636424503560578374365992593621906067892939545819040868476754401729417699889541669764653045345840277172205475528529368144246252452115222857261627980035040628400948491542974314904421647873026445636297248793944159443584167975290177663697452552449810462000428809487780131382807275066232420698511884789819318520201286874779498756707129725050254210959186035086516101860368961192739451198472269010822902331361006387422171825068047877161090638553945714644861438873544069763930388038060804761226527304243521178246000065401117897408779916644553426874566812473166903181539116585282889349151511531344131190930272447135675752805462565247646450139359838187347725034718543821233109536279734921854485935687694520775937601285587689164042418270703572470824429159767494994169677275733433801544779342991218533352602692783686418638202174069537760766954661000856537231417017875470252852415528849004282510567262606053960894708042348678697294888041339656768591101200612355254186140355735878764509085879366271223628799150084568456147429033612789805435825908821987179112161244329503860130028486292242491014040364509392701207913272487514773202693384682941532467012420741706138773973010914965988524597982170878728641376546317907678746859701340726230376417395053195230930885662309487348385377100445752404616)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309521759789248006552533005,6277679483434107963404969816130243608332217648678291552375,766340952269146300684486448641844949315958866240256120,93547479546857563224164335252934976903192698599596,309521759915375184396990732,165506330457177641579229992759609932049,10304662544862787635142154567596307,51427927413588990644885183361443136981173578116522187748194584,85080734083981415483323042964798683419,51427927419571281508140828808430615976090027094277013502343493,2786699488393659201113306591894496119524266519072640866725823346407815676331211126,5136291128030886250688343835146311903375031255936694314930469155617165,51427657598579671868392908657039562462442722588521343562987920,4120019211990728155232030538129,766318296317640132251583229508086377970241411118184851,309518217960325056939211156,1822460533715320677872888363413,3783299521305122719464814524823,309522645683327904588478872,2535602256193159342121871718809,309521760131561158234913178,170161387176930189171688992230809024925,6277739348002808495333452317136066176175456765179850045854,766318296317640132252556854499750110849682680506136992,307104351286267039396542881,307104350853677382245333411,34535655960184314313124,19311171596153290128352622249687463,11419337386788614451940479583725704714811881897,766331816322898932928060870294185220039869765845957065,37192960009647294953931,309520579377813059704207821,766338759927525437819943465138498028379004990920243663,93547122446337720876808011800690064919827710392785,2297839182273552999923379878354,3451190793743317436640961077638463275037714007863684015859410957122005,6277844108440172374454629157235164714856871065741790984663,6277802213400281116595871737224932052821141615623944976857,2535592586705766442863904209370,28272154982345256440962753881753785390754971004029849205306586975498451434,309521760077504773130828267,28272977357814220494485555409120234607113434209143288397556526455882267129,84217697858700807932579264631515913596331067205590265277845697107529347728580491510853941913650477567]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2812088396348945412513127057706263100989697348638970035686302410224886550759998223537282525257281322043360091808525683522001066368967941845191171145205336095909570267022760316425196472075810748371908954946095561360803638868958474056300716736218375314851543074849602463388753441340157370188837849715382453775093041369165202224003946719056861394192181457280269775330388931861625517031946726185050326208092995722811055975633179351661275819038816013131233605344787987061280973950811195050520581727902447770550194283605750852415546237195608665944158042825203949326956042776348171438664382999346357255758495118385925242851160681057066370420958044764972685578493576828657876565534465405487712346942142579873368286701019747510962431034666854666931831817116762217679257702620355002835221116308818286897721244579379387271992812044713373550653634229015265862159881602137198504393208947379412661907999705156352227721790201339318783153666894074434468491613223572529874369474207682200450005709979272222138849667308761380225204782083137931436615456439383079693795093892322688946763799301741747040263544368240350530679127950057953830350565035196580660831315171717836373792262070536601406728207945942738846166206925112154990873060358465594345435358588184270908237811579880151373736872113979745236158924083041875720736683863831872708206397473313110957841928492927454747091577246077706120197106490139358062704913424585304681145342786188679950615092797699399991178878938944497774415209207511800324801730037713035182328627699060597739841626672710246488670290618722753411306891519750618711600287678592567264835883187124588764219096679600262709758602712969265344407054650335853702398019844962374748566524462885211877930131718684015489965271630114683869948629974156120972931931121421332603211053229662096199076078930680449209881009201242307131828546547682337694626925935933682048589077628490106666628286878905382278472448975779387678698353198627134281719556728304263277780467478909120128831570292036289260143801350183082344676730996376079811936611176004096021552949936405844903338476400115200633322815297730492775657215792101076676466501292988591207086154333251012465876021303331820143900869439661555377626027738572021790644584491957942251479923979369049400035143922138120641911918043515156065538370948004685083466925295599389840354648211046473004268873658305592937078445290755906133888619714901714750928140925851123041917698516965138109932953941401344881761946589878381237238250149625622710284326115799214250719222074200631349075405386833566399415309421351526177912973750895655765174038096217187400655454537291809832579638732472844634515017241825526583460921222892336807883046290537935579583933738643268204433069179660627206225657442144838240633418199365951662784241912441835983730944726141971648732939324446822882565569567950776869260758592350681384549490009395250656390866118898596946093093821208842075247160644241154248023586823264143133126217788692008590093755841905352)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51428246217545665928020084940488423098128528491589919111395920,272037975254912675455842899,3050435381382128947448821463636,298638475933664552598551127,766333278002964003490706999172965338478951946991876696,588077058089850242918679794960739932813914,51428123567027525776498061230745713138029147655175016421964379,51428123608940468795220616715217621810301865947658865041914465,4129919103461084667325418224226,28883300214535773545715048137538147,6277847119135507894145259495081926243749076533288065481317,766318296317640132251583199797526319249766064117791622,85080896392775852466333774888106900362,2535592584787124941598879169419,28272154982345256440962753147746682206726585674722079764468135453358439308,2971186667128732985179490139021,51428123608937181843806094955098747514025949171473254966541199,51428123567030448913691531761750704893195824861123135197854608,3109815400085126236027799714705,6277814190041269687030815093889366140086087963018633067410,6277847115115664762194405619346248395380579762757768231828,297428516934256602317962134,207399332364453716669520115029804402107512069906043567522779002904559165603226609280498589,85080896432399606901702925328810687391,6277823156352699582292187879068627048130743400289378155424,51426750328291481685432963560241000585180903720122478484700067,51426921979766507088894556669561905438176515632873904979491748,3451269778765611445431389067614412355543615790379457987256167693728677,6277823170969544785498850625763408140425880561008380394406,3451278010506880157810921705081371136895077035137867184247271117470631,272037975092747905303886762,276875449727126210991504299,696981374102783342633197795423546388790188,5675490061373899046581684136897613491252609549616096909126180095310767,6277679483434107963404969572741305393889554997146780351418,278652986882274440494408645431037031991964174684462926379753874485284870929344,19428912361976140795519092395514235673581861029948839245448994242909142530884643961795,2773112635984218767575747279813,28272154982345256440962753881753774461173069559184650830999940548796758985,93546274979905892675045733931465578265523843939274,4233132914681339817566998829742063250213022313338327849289064465742841,1897368290932106751627774761243397183751540173423036471085480736324898281074637823]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 65824650779153659898669121876325783520535436448105936779578412507119748110475945942677964488360230742696338727458333362932090577788968996054402893382562650502917505777651380519385727812498342160502809736610824198826389084784187861956776657229196707261313402703101261385875794469847086931156644485681977057750074851309786348317273682529199153753291474100733917647801652246756750707579997381805529569485055724375575611594472660230347272923227591919917831931186121530209536397712651950050843548617220622470593426142729588446404145391355960244434063788622489155958510165970225098717400052649312798239139247667674229614332859403412555348912128208497535269654470493199910251787524509854256527600260637305219268128365126481731502371605640002643575636226252589582552234501736919875233227508778652834557594540801443310055392259160825736108483787478606761719646706714995416284430680921983301272533947382162686352308295840454535738688666694298568884862996234449515758144722399866877439813302323111182267770755630433789618555631413814409236149970527520631928317104031229054042666684355209805369124040342005077997475798448285189397251200098957180184246433650504285728142420129310404328876996467582913891849635353932187063894547790946962229573981330086395513563143860043956532219716956779170657559104286153494299169219134444363135096304007428907644003355546494316445367436149188163697098360303185679346039289091839233374410091771905332093145220410472951640880781910001228292006873324438149769161811186064683170018623971801940362840051227597102869037376229312058878082755352400410404138800627441433033969735593021136390738768692681689027906934610880469505826749320126871372436349988773823528627485928892589822917179996547752266408983966702614267433339351445057983717363820772300567167756876383502703501797519822306660075512531796872325409163097443743413554566997482376791914026331314945477525209224815952762131723375435545591860264292635281899954545034007762184824433363629546584436866268494050170145334122026328999177466504457175493001095787843636359504362959082273895535469378541008235372750018893930490009916017576469540665007938331722603943858223204866836580489101422210792448273924882218692477085905362177566358347827776670818152251770109361206154971286614245930571114323463998295201468046284389779913736733395075553230784822419784743286084305342543151245286079521578953564307313710821103167765671812508982708803169700168466144892196898368434415837957097386725341257375821090937762065355046640321927454055752296505095649726613831369464938796310615279178650890694169626102670361536512263859308748629135928077443314784788503045796602230447357034125107019301939322870869359809931474639253963703452860119039012364497454934907805051479828802510913457467414869927576244061422321750757449008366351085112026453209895473499531696221330278504095932418660925508169914536189285542199796677541367389638097678853867800667177795904266868490058925269539729277802721655937329945850395094310888016824)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [442485446296811936375323698,766338759124774833923031322259027966475728692784315457,51426750328292212436213510739896783690264730384080056918391876,6277679483434107963404969572741306602815374611775955057988,6277847115115664653301389505235727523859569463028184694085,307100218566832089459211591,421300192867131271399365169196925805741946448679832289994023025992,307104351142006715783265611,766338759303180795511276307391313712656915584832159053,766338758321833669241944053547902220373504718487862610,307104351141971531410652501,766329624471916239843812836756661100816708887794597206,51427657673417325780016674410843726757022589437205123366829399,2535592586705766480247299554648,766335836299906133705439900021648280090876272967073113,2535592584787124941607737539931,6277823172431001843117427965660871563361593159574466510173,231612009672812625071987949894787755662055874967232631798857482495896501796192,766333278315266993073938218416527432189250449029119330,51428049896484949892319002030648293940637989565063884694797667,421300393906050236073217581847723992421161692595499845225979231590,51427902776912661257758457505374273628343166317615930909572565,28272896464807973215837141253859025481991134040945878943448815170861055467,309522350517443509487975916,6277847118768348289077056784445315982768192724461166181876,2535534551182010454858630217205,51428246196593578232220470514390733612258382770493472189890046,159519692437304378847968515673057312255]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 738195612237511654553817325911729253180410825592557773366993761152443363406135080497060750332205674841490723511368958882799378835972806404641954103481110900180258855214032987023682489505354612470536708374124987859616842708118848029709028580854505769619737394893537946673157538979351545419773734176823958600251474964940016595820273275494090910198717493042479257773067143760127987052324760427095147863645372460261239833258293467987810245517319703656722935986792878563397081182246588652902360503551058658436996882547715212006164827653285295817368165968306218677458582093626570099501568079202520399235929025806374773544890783672619311731934302614066321396756770373884520247262865274219078053835689961619353136525816732828687928881885035339426804237620740450688107396383125987917312756969007365185904526690851017969458109292533749824369247669163712157420776597117616190906957868552894536256160284703244033028592025193933786570998530388454972166684325080957018022176144441290892308542652817134768779746169759782864093907808002418570652175104722580418152931986708755285770796709969508491855789862828608222232734878905012158827734945511939692392932348693746749609493265974840832030178574503198881512514622991807243277254600513696495320584572888372127868838291090583994264726169042939144560557384324005511571951749163136312935917069928659944724170635106346960628785352553775285776084085591161407980167131464249976423339726326089104928006656845106690279088838315120556619873827105752821491904386134492899304177711923764294747409984052258350478800524699021961122808219208640852604519847203259575534834186528188609514345610160233606436884804898496599155175369659404103971899235392410171520044741516725710736096269382214270540612116610171229184626321729767842804038157633680965924758639427003080734159855543082267926790706611888591816302646458426301302263234781562445332465249450458618244837766285973823200040980742809011518708501995952814875602958804988974162804262584300672323806712493393784038381692062157247872113684302607704192658055278540544526242858230709066777408742216707707076224076740866383532009151134808368214510039269630655556609368272986679740871786002996873484193432570826663252668641073232744503753774377912762630896973019268039221798677703872474469020144059681603754116768190334110660262777261863031000863191875214262494513022957392342388657415840895382672060859807720878181184299059813946122369512813879154111664584832569391243833817119695065023522967913299315598988556647856484713755626379266848437331768941872029569064762036544407017314612055230592133252790815849132000537984157606702188157220305798212562053160015717036475693723875760751025130507507999062112898829563357410780163875631885681394310146753613645135620579196600540021817805585954258437072297903277375064224620233559623833448489939827810108029)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [766338759124769389405160587243612552482009784492932669,766338759124834723619609407428597520406636683989532224,28272977359459725934536166707700315113873145667473313555840477146645970502,414716567773385920176635294185055328200034486393028218537802907219,766338759124660496389046476722741031471710054909394518,766338758411036650036066546114045093464098164511784543,33507709397909322960942432741178977,297423793991242603572084359,421299187917798509712637980289581817603610716417995166791652261521,766338759615276890756720185836526832731383669152202430,766340221518452861802915921636120241652120625538842304,6277847115116021595895653592256574628528917012175029452481,2446464529916591988832194576066,421292157171476153965323634683984174572376411330242464642491662019,35273525723131891072708,6277841128439939657406503417472516952798622870928184753861,2816342263238412147141740764056720223979305126874469917997804533879748106190929613,28272977357814220494485555409120234607113433931836256231450326936197021390,2337507670653596717378963685082,3451274720703287828618763805685838540188175665121737139789019429125854,3451278014926670938277705085944048603665852722284419228364729346342626,6277820163197346344941217308043019763102549829151198986227,512288013823484558473207502460186552298927206483333387776352723873031983252746521691219940105826183890949769006137343]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 5677316453309773678373864246680860900112786880366644131950445193603550746654370224694330207023895375710091847274042436965217922447361627484874104891379210534012191544862005393403561215349746126288256324429225595149581153583934606280377961490676803638896563446242466368317630366672502862181450002877130771376829055852972576078491382502976728962505522429434173802343025897224233024025707809142352293956417921169463906813160381991052246331394053949598340942550711584119220512287408991037220711622462230440284925179215686494542818541480161277612219328331711060171400599952437017127498684707977064056219629768559568660516755951263826021562642463849034196268102215759722965431403461516798850242679462348978153862030180015904265882482937776255540735927280250296704850956799217551394754877190023697607172417638474843292893524451428999598433189737096838190571599797595280826890730074615956412463495399737054851023988594354182244350580698942138309982882429845500846483953452912104674983341304765147083248453935027495600206530272746455075396611930890151177374138322747892643038735219059324431022088335784376452169849561751855337898547812542229492757667463186225877683510597874681044213051016555230440541836193168475256300563667258053853295160857349706936770161579315182483447021239630064487517876398038700162716889303894162781886604253579570509643135435760502663343245942639863541980203242109363915146784936857964013562997406673722945429278021213637271830689410210561266121373607099284612023405890403662905042036604717113656875373392307380543165043188281594958232538732785299572821246925715892592387312268053605391303073826207416916226029119303736998624058420484876237217439457515887754383009706437434300157496717031335753768861531488867612425569557285697292240390054531402437886626530553824367555827643713365783869604255979813507875353335096649230440230838066372726109091440494628535143996877141501797967633158734716616152673198847123681209308701911948489141298104054708026725102406637698011362704674922413577374420416653609709169090036642232175684533270397116870384809734804902766600235627229205137503765928774824993615568972483174104524705693065515448437955887314118548413244432401432764734099459674097300333848717806453411771368111673131302695499490841331726581808983134065660106010536248060623058847875885773518656956532637216612412202458931752582451623267383386950279076821540025963860678875679758693891160049090108896762770703142321551229405618547480255696235159026743903833214588039648976500879052362920713022881952105227663105897812249392765471485639976315232688465757637950080704905452813224150248885154971565750479394941605632315567273596298663595517786843219479477020012465157601760503716477009804827806554548531266918485604111622796270652104688150632007311024074786771151135500420292319651788690647318379536734459062584586950818446960093537039479302942191389904)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [28272154982345256440962753149709518059270864965559958070101631292927295591,81091670744159159619976816494625865914,93546810197790657653528709829494417298505942352060,3050424504739119251528302051518,93544713905961930206591137111434640798107196375232,276876482798848541182443714,766318296317640132251583229508087411294154313514270915,3451251684643919668157108866989427948242729864540000938943936894255302,249917580774117165003100735619352641735,2515727510405383919149984170184,3451282950636873798942372553163918171898051282139776836867814749290706,51428123516135114646285984938117180670790694112538231081189681,2228553225847373309856448692581,421298585340491976676438347312205525916182329982493213764592517480,51428049896484949892319002030648293940639022582732012429689196,6228756360646544170424594925253485975407372702866285248902,51428246055913815216862724457222509473323639492247536867754411,3451274722712352777639713355529128377058690648068000255549037277004205,6277847119135150967884549020266139894202505005086346232240,3451291181373634645049677096130873093791678223704871872757511430259123,3451291182177103658194956293819461176034657937050359566980831342150071,340167535111974136871752015417792233431364921383327743549510841740588637143499,231612230515202580580327053488161688652524978246609508352517759180494836515293,231612230515202580580327053488161688652524978246599604832203458110700846498278,3833465556403358872119160568126038677821269216202557757704393432273687420100293356625254429181257035261347291342213792242,1699015334433254696213453028987461012792924832982070961501313873913181561009341783176943944191]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 534326398643312401583629693826550731056575294360402861880020330238817680648735970918167733033295150885863574184100137674965432366655419494224787719093700163434384733791123304798791277979750638188947485657900311661062919882538479693943001325496822091584202635266182552683379351880321648809191012057289903223049129891616327858955772090199607816207159020746927254246952880553497519474850529790432073512058226107048286061181370397513674637131940057483331491752336474796062512034012168017124194334677034550766331265843318359030441328891884776933785007272914346945709070460905654097755004376724743406142061201188920729707104031244267593080647551869464576501663830822882667958863716106756749020945198554885523466202953367842107203180772262605753505260080296489280479617996293992488994855556580532529046600246635621607574760911668929610817257651736598741839880315825554954618284666835113426337062525466477166747655794527199666309987459239428925327180245228310063666457929670505964307051391191055401065704797122132511242596003332226737020791158797248298942882514634704582473163172825579020484723546607764749981814958204230992852438249191844557634329379511666810201127083835802928002963847126102201430605789608814993899450570232594620074530178773605825816463705890432513766711649020726255700230322633759367502622931975113958547156686557518563279732051955537946356744422872440374866191167356426329392470676578833601293921186380515458677853953540515570427907162728178105783588444842830385658423628622360498366356778872524533824869844046574932036259519066428555012501359550106455401696483269302377550186162995555324653922281279500944980158110584056884719347675538705808732768639285662871459042332646463395443567652213626099534970346884371206122021582791330923639052829538964574413090508463557145670109611306032442965705184790307507249092581040367934326271363040775811146735714630297203396113778539196455395133884956840870120091617716256186747419551545831294582673617571934798908119880160674237432866231641907815539870408867222633691367799581315757325545503315843898473167967401967114244176797248668136281992741226922789655255345449248728480807379706681552005100294956404577971529674832890319085414509847600379384126388623733073688317011262821710897382140616655733067125410625982278162020095614302721158807136249748162978424522630914616271478950405886657248222897329302727355753858039295736934429833712964503911052227418582602318462939717855646008335717167376187725122989953226058088018297860274703838095181016023610932524198236536371662921745608226347536515839116193776150558433660196839157742799782282433950916066197143738241551478206630014453470350155877889993172390504918494131879043918401086736970012663329705100211783066864818543242120963890182428895251726852016711838682341740781052602869511114985136039841718332609225580141488621886669721178959630876410488742828590696)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [766332913118111172777373661983410165601041092290462234,51428246175650260170714719024096691512397142105266289768841838,696981374021653712682104292167166415258243,2297896008576269410524477964933,51427804804960407880071424211310082396165882604388919960584838,421300193038654023936194757566214551907796152679241417497462653619,51428246055913815216862724457222529296083255192373908053377723,686226827153271211791058362635823476576447761216503667446122332869,231612229773731638805541734858337932354340243159709216275551569339616028574449,28272977267301225440129606305949454633098174065234156322687289527370564346,231611125804395035918003203817566384114592696312666207504517647808462220346108,3451291170324856621109571082269220536266866951322528847977689054495523,11330150744199752538069237777687062959955034919,83086567591561058623177678062009893673,6277847120231589580542736200573576366403674409298208146218,6277865079894861334756820097741463355996405864429581157182,3763492480381408793662777606976,233350577491257730370650946,1383012558077246512755287139953263919940422,418008781601079123881646238105883847726105499058829722627471754066,37486918601672762573738,35049261689694742664409618054464429,270830671865974234771112920,93547211872543747699436209975536897988513681032168,2416744297419774144188091253737,766318296317640132251583179984427337099913692682404842,2109704938332592719011907388395,2387028893689268060276178306029,51427657598579671823775084040616139832028261642723774397072367,93547211611204231204745271981304858423572190118905,766338757518985062029273149214094091755443751145096188,92816594852925567475382540527018660462681322931199]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 336409273822291944394992405184856796992342991813132533186957858210505507026919094337486861798518248766486695445174291585964051685439462267032676083705176372903767554436066684031273020644766370675029070940759260548964322825411652955791415053651485681955795909499712254550910796230450047078603887617657509323256529137197542045619690288141639404919948928184897546281142129291796410799430117916437565059939068157818241867046471713453685199603468807274782751580835898849095954200947189095849528388093238077541316447895278005971080032424888196385493510159399325495194189673983103888078097355948729400182894453862655786268162042532554211496309959825766177215352762148381485705776789274926746872321958323513024869600243094884616611994155513043143921476130575714503742599937548908354986594962670135925358713470703186647693616307511222500945565362463977744446594574319122223310756565658263707157123724892384249830941776730196086099068336004268626528889436294726364844581873578235739406970032760673363688815599140168079019859124713035779491237033398264182800219059437312319728691266015563688319296119644668420075458051690289057158865564637629477745396830627595610524187112797588889810786562344536751015701879634476767816690456079982507426412040831180989292250192409134971427535168498514959777451681567603577207327488441874642137765322584402209454473000386841153085607167637612844949644145350010474195467062698193618874463177811298759485992099617310880419234278718903289570749507321157867348982436388430887874174738346806776149180092622317467276682382048842698778458435627889523158938083546220627001376544017566239442279838559472206816361864251049290731051166505657118298789355186384376633048187334888317538802807560919059207301421542287754842039712378624690699457622337873128550133942115523145804783292473148765709713268071053612562724484908680507238762769777351409824490805580385111862359943365204664402835710690399806550647902253405361747988629785179308316016236572365147422728331173633051577259962256722189234728580238258888999987322365811656769646205236768431049851896396551351894316685713534783622781957320682075109750724546708298915355229759955514924704378069100877100623540849558582138895754323629098981180204601979004377826935117786199178536573724335539007817583938249777091522966790862948802555027571177831910291558022811028549271685267328089619404113935339775091049198514421789491817266069902666591763755123713755470698344086167717010160817000618095505682877981350605616936726789042831953568655457220998833678485451049987584242849865089505325985571180413891568168438609528873890905079890800240110752259706265439147744705775094781528687348632628356408415164737607492557846034697622636657169978893420065085537296737178456670994097497840693427938026071236579639072213461809580575003830795143742430913962337519455698822567094298185864930403552141232836173203525128820731524105707863178988915622792241466547342429055266540131951096563572)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [28272869511440713338970207499011712904345203283461310472552280502853616712,93547211611204231204745257472571709569535653102810,85080734083962077393206224299293131997,421299789955534909508970580493611111678448749886515470746510607588,51428197183674668926083995826345847363040401123114052941694196,51428270734492856620509073857740438275670257884023462290703605,51426750328292212436213509408072570122421481266308385895924982,421289344858250220323792898353039862276750372397876795308024186116,766340952269342305986694578678936981711976261293098245,93547211611204231204745257472423324969013050000646,51428246055913815216862724457303946140213753541137361179460877,766338759124834723619609407428597520406636683989533968,421295371660631731961481324800743922691688875321495361561000592664,766325604004249083903009316056648703146226745521653017,421299188236497717644042336352793351002205565324356134030852670746,2287990063768978781201242539291,766340949771441058383650454741347004417804853572977973,6277820163197346344941217308052961970960837362810128123272,3451190793743317436640961077845400153719588008485597954856001931232705,6277679483434107963404969491611697202427390876371343328727,275661653156300639505401304,6277865060527645150278864525251023015175201193057848346076,2387028893541549979299991537117,6277823156352699598630393789249016979613496753134983628259,51426750328291481685432963559673053492525107599277805106808296,51426750328292212436246184493342589561139073094128937498265076,51426750328292212436213514727662187898814843324201367189276159]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 54572773370999169297449383407476156156541795894561047751080842743802585467425254728282841166544856282639676301770561584508508008308297307301373556715455528564586164409757937365443971194930162195528063636142906123468716244444279902076193585690199129075142026348406615162165597249909023959393854904087667459078689438756678744664243016823577510553817909886887445418404002566557182913492327404628931471569288963999519274562158557839495934836099954671464580052266893153620466753397612534364126839101880854646199808171267091009835837319680092815654292375241652284025455537207280096210976249269665877148639529290691086667772620401752102791434635687248467510156796457094491581311950738364786159393201692565447555026953049989653098148572651758873039543756753107339828058983952040112247973276744733491075231280748376684827165093546550691557879483138848128953542201701933262883151153669573178204348618281728787580144371061103099590388150432801542205575867495904811085335151883788065796189295836372375438694715772820204731318361700218818301805495026768738902175412583216384574911195765680398218545240801658733626173384923805688815648803583116280459854695951226091260023859178867496163513041100615887540288160710189600041357134539524157455808495090607751204733486625083853093325631630972561579891266266931346317163048190801606680287092108343849243832918461053186114863466853777717420778348569968869309330470615300711831777570050875689550256150487737073780757691798401847190953994575740967937329067178593872633076794874873554449159562200658584712750286351298967290377999491969424330759819957732479308974246593918631155537739674301578889579571861513583770557923643009241962974376531717712461161043026070206795936313188298468487707350676666912040134898558392183778413574843641229199081444862651863443175078949854820452491672865476511750739754480711810919051201894129802055631510180800156833421487101174950363803301939830563067212321670608815061105740595631435653702873966806561700134723193050778115307493924701936741881019618292997427922886442595745981482699346970201394589056731071981083612751673479222471983568143894774935868473433665728768919988058362781606938534350589269577618355097066872393488413274417810591910544866565205014642916930124267976512462236719781529570553702815481044262213815827089721592993848006246670748023164848469546248976614684401765497693389451157881175955922290026524500630281444376526712474049720910226385259047206657090983201927509962874991271774361091540563676359205812932386126700618200615261356438077828555350699228531023419244383629706447801548121941027969019678834549836574936189318056438432156264368037869610375176489442586131433725501739630461739991002699210670294336991930658930787374460786860295128906467413489707447759109657210541946286851660118477161409964513820539520163547206672850143594206420526144888087174830844715455842335844107026600)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [766318296317640132251583189894002020470003943661848142,421287938689369804643460964628023412794529929911900699651074344533,304684285785468187633436246,421296978868443102110614927148086067496458936230482797302352627287,51427633057697468861324834941852286907421251063270312022296152,51427853865767976184244052285135291693735251319036878255474266,51427804813938047062785828112105836734229585022363568988145243,766318296317640132252232395375676049891922379015636572,6277865077335092401881384919760566658879486066477799753309,6277865077336965686258127060506338101014028540028447540830,6277811199078837873579665114187281586621237143737178965599,93544713905961930206571330070805714425738620749408,766332913207314153571496154549553038691634538314384993,6277817185387938705523658303212283379001214961224298972770,6277775271713589344927560657208955338370638143531106354787,6277775271713232511224318598777372694312214698741493843556,299847992139194518105278053,766318296317640132252232335940045283470862557644244582,766318296317640132252232335940045283470862557644244583,421299389324558335042680040613461448058709072128433489449512781416,51427633057697468861319381119142192482353415455008639252088425,51427534977982853444432446184202099931811836291227471668758122,28272680747380799701391710385053957041343407869088429844603276538460685931,37192905946661630953068,51428099056069567857138034068437745293032832738453483146364525,421295170008657664911973047848306638068199706692161432004867835502,421296576962274579681180847753239934402598793301763155159456073327,421294366539635535416790637260585039346598759944086935298960180848,253896665257491712495839708123055703666,766318296362257958197234558780852959789476293622810227,6277679483799617193552411255434713025273174308467116525172,2495990593821332564853233469045,37193104116044648728182,51426750331286464049581353004521159199522400547132195846145656,3451225350142563772868250883435589618634848075840725787684643752298105,766340585823301198429205778053089845614296831838570106,28272734691963934147667868760779410713204189447023673994568118866235803260,421295773493249458126459217377952412895941109731430828365527303805,6277679483434107968858793337639911997166574755725333415550,6277814192599566536601567324884740197747932154001010116223,421296174957993408792166767820754108284618654641342575316351501952,421289545725502758446008650980983443999082415910650079467015685763,51427853853801566153187951916613001865511424320746996012336772,51427535064795685638721857986972134621130860026681513427256965,6277811196886094801188943063172640551744814350300148582022,3451291178159684969800029116489593469263670750334310949464778651125384,6277679483434107963404969897259890487339052798056362067593,766318296362257958197234558779644033969861664448104160,1328616569487384284585354351132468401587960,5136291128030886250688343835157220877779866661165285459504107890329337,6277799224630547926496864526692062220871128956744634910476,93547479220146613572222955901338555302463401281315,4278474325141597772667568867108,51427534977982853444432446184283348425769726550763878999312165,3451291181574403749022937663531046581435186511710767281727072714016551,51428049896484949892319002030648293951519945255074033707697960,421289344858250220323792898353040592621778813951534129547780212524,3109858921414632362676747093805,766339853645213060206461801978931982005900812024235822,2079954714274128687559286910703878406129457,421298584923653189926425802532353539133640308727644954611498272650,766340586893736967958919156990210657245030325308278668,6277862067372291896589688044094544615212885842004391446415,51426750328292212480891235021946139273754003319650026830350246,6277862067372291896589688530991254823473309305540120594352,6277862067372291896589688044094576047432724551269900273633,307095643360032216693229538,2816295222481721490096013636719079679394153003910375125420533623306876844674303991,15543115086471192370854211773052582461732844867471761037452425361787267465142341126143]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 121423542033594348433452333088942741960156411947381547481177866180620230892707304361868864661856092155880003796044141316653513194191113925850524117318915623959301136123605088731748302858729866297204549047746408429103437989434973010815251589393238556898758566827543012865751194665990502449412262871027676813384022322289089810050942738803759906642251135237892934769852370189693756096560221426120858476936993726734639281210563781394072186381693683613417069437623544988730726487334763554268872790678886935132610436706288420054874510697887912334277366435989859487567500244198462119914751869792101192613930153887378102443288467976178815922407624929435766188572926672802223295540886936890163888236057376692790285619873885542408032974855595044169643057776496342975919523480750283131807970055020178856551329981202000225014778163629119682357396991784618251645452804167541086434518871446066890736676611826357378249136083988640252522654658058664112840554925140323721421464126986900526804999556287398609873816348586523988834328537775019139814783420701176053827325504648751861473702830674776997984613488521802161228042475360179183316959427647924852333292193113485403302350875188984672498211886791025656451880819976713540959752158181191111049971524592065983489371518033183182931932628366805756753320181061611753557330583837074678938494049995966292951759292643516430310641754549302271171638661233641837309727277029803978334525354447782864868591787021753359342524398994227045989379359021612802814888925947191103359271390338664799712627869667730324286569595853159980728846244991887834893686811222198538387113794444682792008170950035174796865980233313535795826804846875485369350616335343049142513816720712240191395900566517546651731996766225417603503635958629023570162218071956993849988077008020298701901728541846489117279610092055625465249355358233524231867171876086339627219907305432404655180637472324646858137489705997910311469223175445596926239219077151944735505641152022981004736268470577923214271151237243006384943398580601580640088461421458775423307235242112900596341999623212907327965237266410314511916286626716239288694912641092504398404297550171144147549291630403251547533086502750693279320530639959542199957133898480476004498344819385194553769010584799397966635838117004694626735439588113542084349440280992777445989454085139832960327637478231255582042532251261039938434566176259065139003199408977176705656044805419019961946219984843368916871224975243978150972424701215700685557483385406049358347581470998085919816455045138970923882693086520144649421378025756683248219175061511684746741997628929274127912986869015470706830995526494350687138929602136319933051535495198684837155242047104100637489995093361552308161843722735565015358065388047677823014099129927555922515280300202401520322519900786639773759651843507006855719327363787612431888171959787662455579968494826097927884028363396489397042605556406698891904292022799792725549395462509208049603471995542983209966659621692299965023512630971322214077658228216340117033481382201722740626920980911889605752970854587713492096173574949293774718214232238750897676041383680291725024537249153214985352241613502)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [71786750255107462419930750298952288291,93547434618656216510976672829606303654207242553462,51427657685392870151704602525543473993228375864897119064606843,10080231884166537601965803716526082318086971971566318917585149997398440223640702540918007015819391,51426750328292212436213509406530661283348433647224292750772353,51427633057697468861319381119061023229857552073489617702537348,1188376219955620564993221667436356925133852393672886406,24989077542822864854470062235633799,6277775274270860376553398705633827197966434077700255041675,275660765694750343681984656,83086648552774337922876268131118401688,6277679483434107963409623168919645747206349579373390514423,421295370875916191537326180710886141725646349043445438493463333145,149554458494732306290311559776452528412,766339853645213060206461801977718186245850724602136874,22828256795856013713519219098606515625358972594486304530156627080509475989178161744171,93544713905961930206492087396310719500819442878780,51426750328292212436213509407747972291028973806746238010706304,51428074545133534647887231134221088323979669166227111531694466,51427804813944258444744484449508133055617548521095086137067908,6277772272711694285914393609698415271311445656009247738248,295011698492808666714130879,229721881895317947999013331,1263254437762058349035416018315208904067543,2079975986060465126878626824642118815795672,93544713905961930206541619509863423745494835710425,93544713905961930206492087399263711775282980899290,421296977813957456275988354834036928630947667342792086910215309787,6277772283674250047233294430962127064351977062810095372764,6277769279556341032225217128551916559746333939715844524509,766332180761622519478097488904175850568268451398732254,51427755732176929784200044899994397982751245701884475306592735,11419337354883329004485505062551558861413075424,6277679483434107968858793337639908369798820101479103646178,6277775265867047539603570090844992573681345859957334395363,766329624471916239843812866484148628453918780260010468,6277679483434107963409622682022968180534306297501374138853,28272896453289642010192757037906008361233413247198491627913595604914588134,28272896471382759954182630493849645441127374085339360330494177733365909991,11419032459223868433409678636074011777160923624,22828256843804267740078508216532381614567031318139334245911011253448015361494283110891,6277814191503440422940924121077512860146462498235824392684,10421496534985798134933612197788371383132596281660163639793,470665730144193220268757399720810478957308945122459001973568653812,372367600248345565317450229,372361697308262978403551734,51426921979766872598119250287236311313079879190738085298489847,51428049968321774496635539777634621061110930022425969487694328,28272896446706419313065395923739167327793972462842697648197434583893330425,19959802654301111958844889001019898,10142403264407387631141205342046715,10304662541236600490123030164851196,421298183679600565016938941123759506157012205539422050803678366205,5068976840254725541150595003081427638915276886251193679570875078986238,340167534289598669313180731216170126566709397497864594537847741024672606734847]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 104736406310052681250993926379132664552157245403162111245183284227784281693140294629378659448225649068654539952491249867665498568879036355460896522547994443362634693362326670448210977660301553492437042398332030559796609468272795075902497731076188153145813124649377229541281818226039744894986002215535553773792660836365677796964129944459428767437569279909363105527693992813141385846884728817492327736947020864064069858908097319187650391984200515447928447081281615420771032569671868273818125337193408451601000064636933545873456423235127807024669473642293694315424799326248839273036612742234784005639837451287740424230997408662639891743087443844936454077547352315575740558166290075636388071722747896607648257752103559533297162946038214080778200073872248588452246070891665463178476566265328761985513966882278658778075543975475664432575626778911540085748419938280349560769734676227560982411929672597858189921639838083707521771821865400579267684717958704498013468357178432579015523880673673245100436332121425173838155585482872944993504302350911455083390121230948798107336064117523272629482248894019212435909063288414151561796589370948852573414073958807311063015885754517534789781614943787129159014563588560731258099198315014555220606865185448361539299808947577624689734162732200212722722330616488828473575717220590130231551948301345747113515870863035093197192354883974240364496713668327386381777755750750215321915170341640920857920497798754891396347518885735341087535141040684531393513710888569684123874894316508894544533082997716126770230994883807978367135457016024210294214438190532050647846982788303117919252688431725349233524111661757744874104436773162375085073617654907312102104156454514858529888790401668449481181647331872160823501864468438732098490330526001420356374640641275752602202555948082735660413531704370211842329627009573070050922354460390406365463027103710663673182551039268874969889291097928377527595130047593519349950341927852414933157700388009704010703818106618097471973108220030319802617024560521041946937295139348934610267954791127092333723897108768468794911681849910475159953089338843180106140826770129970526797034228732732593407037370507468327395846041443564507212045466568269588571155404497004860458465485752401879706069452724951757438196289480132098752404136399595553222256744304268100586083103368249791978138080676043368022265259543556741076267981067939990996995379365250760623306748212028148907535191870680163104951800022763935259950352352771094281284475136874614576246775504184502353664954889038894894745149933984727451926824882294664818368935416766990662714661792549003762294609086199251402348374574640115381060097566005069362180646312150311007969427043500958130542996758418131293080652217979177554085969749329285498698940276078937633951587316854285699774138516802706098120012398696193382748691838724181707733575607073751765268034285845911941667861679820513719731116081689494626317084728875600592852476536461466415631288635403223239267069831867613543253212661849418106029409729328807377973302963032737520102)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [421287938689369804277461069072260047155303889449013919253913848320,162184639830002964426851069975206480385,7700023915606543264524587047583105124840515679555063040517,93547122408223437082252691329550486577146158828039,766339489429464257869893115734443023673863893000047112,93544713916852960033483374641149053116286930176521,51428148134854337229727177136418684496048598110163094692350479,34093708813911246162450,33797732151842458159636,766318296317623789392969356252919012942379166568204822,51427633153482824982592538661845112652379940260091559851510304,51427657673408555655117314118394685428052097146138543791720995,6277775265867047539604235840776682006615838637147314113061,93544713905961930206492087387308708392848644819496,766318296317640132251583179954209504956419127526214185,93544713905961930206492087396753513429377723320874,766318296317640132251583179954209800176381900916967979,76737569292850219765092094878700709096909721864798826795551281,76737569292850219765092094878700709096909721864798826795551282,421287938689369804277461069072259803766370511741674605850059917875,421287938689369804277461069072924661103679954297040269061427481140,28272154982345256440962753149575637353529105623298570611593416882851990069,3451190793743317436640961077839954306296100937367344425960104569260598,9367379064068630342418468613122643943619720787636346341943,63078595916648802422985417093800797186321315085569872257206840,7700023915606543264524587047583107542839836954390677801530,626988663089707794273479472063758777267459870109459755240535804476,421287938689369804277461069072259722587214495120801798100532120125,628634167647029000315634441246316208921889273825563594454958787134,345595288890483621935400191073431110571381989580557295947220024971715591719488,51426750328292212436213509406693197909522216947466793188248131,51427780285024446339240738826412760404501549199147165933816389,18580678008860769471511811558918726,496993803061332516943236906641726707545973953881788581783506831944,496993804189261208738204229850773787864294761209900361182018587209,2535534551181848309878882093642,421298987589921543154945883764621986408185105440721578195485641306,340167534720964398809436445349572425661574170327187198180604345560562121755246,14050863421204226818425133919972995872260508277,7724543844260397486258320600017512498780432448655524809334,28272923434629476104257081575876652114236017103304806763409950701549701757,630279672204350206357789410428873559367440003488571613147497810563,299846662568207817819998853,766318296317640132252070076663217103377340686501595788,3451251678215480912164925362931621499933401673318438909107219066538641,6277790243336005328993812677324799041096708193178216745618,2287990063768978781193726249619,496993803061332516943236906641722813293612237377820618605411748501,692808845382556035959678239366052878556783966382647647954744953494,766318296362257958197234618212855178404693106637589160,496993803061332516943236906648376660617904019760347319168150325935,6277772279288630081647105532988949534047064069079387523771,421287938689369804277461107203825428258494040214838433618719066817,51427633057697468861319381118411649362949409030027712352668366,2535534551181992440460120738511,270827868807679305020033744,421287938689369804277461069043676290016272450606727842249736080082,22342589572799581445789353621900656853708713092620509560401556299802070291250886036188,51428098936341892091532329368122639256711583594408188866644706,3050387024349236269293706070809,231611567691420631913925168104251622775268971182200541361625168161398798601024,11419032459223868433409678637172903282526833603,28272154982345256440962753149620255180138559297514229614143436458807577556,51427657673411113461404939669667996136118699089162600806009814,6277814190041760265310898973043159454748994273049969085401,15542781572686890725717552580111773648136993450837384387005704919867261493718060682239]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 577129591669643533413386160363261391190914840633901397934117487509867614922539346419552092017877992252332669511071442550664262482014320648451278343515301582691783164577312681727425046879564795900414963339970978413706051418789014929926787159164585712279104839481449098052579831263992540933944538554252242238213765365536989138340229501233958023399186192511023254520880207595765868665399499865250780387918838847535353449350099831693016545131954004767940203376353473442833240709291419219775518747207017527277828538518137059825642673221539766786042580171474182091762296322068177338644681117561025648395725096163769827331866759398794166911140474902756344035387407783417997753295216386884722897211716939545290851858143911850831595560269297586629866822260812485204123288735467814684523954593641845094006635886929030467544222627627347378243090333704873094076399634978084391260344875642927592366972205047136743958929733632535832598265347947645286948712644348260242041458808461753256813330591749820122031353951636597547333865214392751802399345457814146165057059768468775665366747017987045628418690713033672891085384892373937704143941352294380458614189654842291011449404386919907981613402518394699853141196712438004412014795528044166265747572029587237117331647095260631541799012832165744526750331851184418778789958435641796816699123559805196435083622920851775756225313454045230949328664334662738671638606388358926251581000942186231854687458391301043336546206766614787278668753312593268061875205751731994853154496428324820968507417769241520487784460039842924263168170959567594461658681436022372964629351112046443628454960367560424612623429806812180172901329587841334492871283578173202619965197276355241064510280662885249593386481397575253636329861543077169937285576404175442056669517438822950412091089870284650354637599077281785698387983214372525092901698239841519954380901193483766202507850320068760655159913678062602492301643637318790430290233094330011499659977382562633369419539984016343766804858281792464291074090134175676747288946025747953585758196725989490871057710515070063341463872411523725273433071185271256552712254588718672568477556080997892886238793837231805404609087599821507003490223781517736383192645761830231017471838477168765104295783036797094526806069211763305305091446813750148588480039424299071343408193830199699540012960145910756072631642806072907294601248312314153449345582365778652645533812685137869814932051204806361324273900485592542281207731251278344271342008761911788146768472850624526944189360174515826215192859246958808465714033273703290676629765463631554078537541461788396375604908108294095377439308862702722454051840654556919262966755108909560938046199950968785339351063768801619557669062096858578499829554429864790128740064533581134420138684680975790771313583946847711551853869738006310309495144061811986709458308768862836797176845936429110835414086765782903863532327126670210088163357185362937057224219760214639522663237919010066467228742529898776802331236410853657887601514771774175898929724811267653163886301781973935325033542999798701131311068806662617899367313233531355364548490568209821865302831653246501753134978384918462535430)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [6277790243336317561206657674510098612538084792519953402900,6277679483434107963404969410184915697559739188591730281493,11419032459223868433409678637046802492960460237,15543189201553911405468849071052590555052349413885887937575512019424209999974393892305,1219712915330259224498329687984173848415703,252571818975264871748056803283875679709,1043087759182008169516526085740615928111124593541599100032255162205324380403044273778295492086,1043087760274796492050384641175434920078858805178389948238245473736579924769096994901621919229,1230497058054803988747041317900252260711237825338607590040020346393585553364508428174607207935]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 43773020855587029063249564324207233267163192540146713845148647511028754703920134916954821225593755868575997046037250008759706183000242555384672930381381784820181731940967627047846230091481863754778857949613731363521690528942936245185875750015534990290922924691467574706137601859534257621754568696840992868855400453016136370051797217956953586171414115127534066311001923722085732805995192124507179320765070657183052563740734587589576025861122025498047999065007063799711406286010682326396230012720795195871770135773034221691132165941554291040883654630649258835506224029806485026775932875525133189515162544856790099096751634636549341111052068837184898868223039431933349825022743245697361517747423628490848966988651077277074172166248164660061858190568998775681623429011910079714629421402184746111846241232686605084728505666393283380128964175610102667165479671336908391617939976120847418064448060237910734585896341309923275408493775050017635136243549292827204051539437775402313239390173841540873475074401896090981363327149150796906434174948034667647688502798090077659868005015188907311440573792818205789589295912435588690541527185730723560087694076744317190757188688111136204683626507161725758623018955868163186071419738632297499264612476475722012116514790367580754070348212562483389873201258969661177469214536676842168483272871513407086646678586218105183125607333360456271028587344246414534088617791899635476639481620310870675742142090483868993367307222685773816252004538401510971822313415041617948683807457339393247840921261951759771182836804293508379905472715594637932998649706626293370149982478940789915267719176701150344936387057463389103424894362081805157422961967292083268033017330524181975131395618433892214488674091059232891536282965093367683427059565391110176590825921316766437095984699837131969586945433216677665918089190623132538990859606407381038645782202076198222097103423142281366404707611591775982003363982392233671317075392457872981075315422673856583850828156268944818712917852729817391127756991105857459182103977685456067245074969662506218236763553586954453316309336114995457518847137771331640753244503238597774273175862661577529083120964802621339434398377117496931139774326882032702479045272551154199547238840809813031100230878379907238965118393392671342199761189374863163269456798853871533214577908516549122967349165312177465704222067740714169542638951077743535403883832893242278342514150534613004295449580536345767501269141090983706518663116402910362432806515824290224881959898610572175210324296170139953099906996163493639309088319990197745585243146535830672242173816186216569743918836101633040764377443000786621739199874428847744454437121536496157305472884893368429734956562055858166838665647793340052653823007080478045013334942397426605376423197103897729205823738700056572805816310937786681142284741030871902368)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1393924860745101127125204911630128390786884]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 325 s31 19968 (Replay.Compact.unpack 325 19968 16913552770808473261823372538524390567391173989680668955705380002677971137905568049126544526995776855773305511541236949605809646788233213799376452588659564412401568010095585344717398340217913541020969319902498723394336803988581219088695239328111192331328322679318916937985413254248931535687796688673045719296103698145223967953300200808344603558220320763136212127487901752271428272383159786843770176111814880137253301390412495637329237376195624948090630073052836065297054616686546331974080523235476285665124124621612671610071442154849963591364863659780775252179889231866060226916478404487868570731063541780691824695325286495397107703616434657874278368710143808510330591336691288745845849616165466242759474900904050076734789545627054746981857283990934355923052830164648114824887347083910781524745283831957264177866444582950162129172793504008258495266640431212279684730813167600373185604755376833681167674219215854858926863180785553691716572055117893593543012241037688714707898779145307696463512606204589324631365224402740035689020606232676112595883582940302203100684770473882187614099074366298931915754788762720168273615125218015642224147039877523110270392212654394920363576417860499797571085192136608185685749708358789662547799932099582832580599773536906460530242043225595966027621550198321495695448454608825760373790936783849546386703340909424373141540806178749317671314964474640819153158197431047171408980550069514080505341820067359513586413632465840454695293863434634703673664092897836666602688825219703890121777717246762571984612125902181270163362672496712871365923340015879753426014949770151525911641788192087687140831054720374918299390275827064851389019013004527809422321025987069115742236162895744769260460799706711198461109215076)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437020166623798474492311495160973772389722665488626806161408 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20292
  rw [show get s32 20292 = 115792089237316195437020166623798474492311495160973772389722665488626806161408 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195437020166623798474492311495160973772389722665488626806161408 : Nat).testBit i → i=45 ∨ i=53 ∨ i=59 ∨ i=157 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437020166623798474492311495160973772389722665488626806161408 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437020166623798474492311495160973772389722665488626806161408 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437020166623798474492311495160973772389722665488626806161408 : Nat).testBit i.val → i.val=45 ∨ i.val=53 ∨ i.val=59 ∨ i.val=157 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
