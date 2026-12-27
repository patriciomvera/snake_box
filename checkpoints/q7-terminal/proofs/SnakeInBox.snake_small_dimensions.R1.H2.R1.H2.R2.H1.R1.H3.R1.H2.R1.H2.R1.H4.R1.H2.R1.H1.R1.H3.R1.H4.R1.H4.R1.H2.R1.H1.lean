import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 7231862348606289805445) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 7379382255801213173892) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (leaf 42334217805837) (.fork (leaf 112709673787525) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 45631141994499) (leaf 83023128322179))) (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29139004465171)))) (.fork (.fork (leaf 46732801122323) (.fork (leaf 29139004465157) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 117110136283283)) (.fork (leaf 6641530511650192507012) (leaf 7822230220957885309074))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822230220957885309060) (.fork (leaf 100615985488019) (leaf 118208171532435))) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (leaf 1269787) (.fork (leaf 50029859676187) (leaf 102815008776339))) (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 8043492070650799079562))))) (.fork (.fork (.fork (leaf 18143888187405) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 1302559) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 88521357615255) (leaf 88521357582479)) (.fork (leaf 122606352326807) (leaf 122606218076311))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910))) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (leaf 18144022470673) (.fork (leaf 53328528793629) (leaf 53328528777233))) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 8264866511433774596240) (leaf 23641983311875))) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 29139809902627)) (.fork (leaf 29140078338083) (leaf 55528894275619))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 125905424130211) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1384489) (leaf 31339370061861)) (.fork (leaf 89464347826477860678582308) (leaf 101716168335525))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101716705222823) (.fork (leaf 101716168335497) (leaf 128105521160359))) (.fork (leaf 128104447402121) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)) (.fork (leaf 103915460059301) (leaf 130304812884139))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (leaf 131403519221927) (.fork (leaf 131403384971431) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 1450033))) (.fork (leaf 26941189365801) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 62125695688745) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (leaf 62125695672337) (.fork (leaf 106114751783081) (leaf 97318524493969)))) (.fork (.fork (leaf 132503030849705) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132503030833321) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723)))) (.fork (.fork (leaf 133602945179827) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103916265447589) (.fork (leaf 134702859493557) (leaf 1499191))) (.fork (leaf 100617327796375) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 31339772813353)))) (.fork (.fork (leaf 66524279119913) (.fork (leaf 94300641436780481776779288) (leaf 136901614297269))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (leaf 103916399583387) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 106115557187765))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557187757) (.fork (leaf 139101174472891) (leaf 69823216607263))) (.fork (leaf 96111964126363120197550110) (.fork (leaf 106115691405495) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691405471) (.fork (leaf 140200686117051) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015911309487))) (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833759) (leaf 1581121)) (.fork (leaf 106115557171377) (leaf 106115557105825))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933327044768) (.fork (leaf 1613893) (leaf 97926090784102505085681668))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 70))))) (.fork (.fork (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 57729259987013) (leaf 57729796874311)) (.fork (leaf 57730333745223) (leaf 57729259986953))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))) (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 59929625469003) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8855446076609906966672) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605092909203)) (.fork (leaf 8043744303020015894674) (leaf 1744981))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 121510330785989))) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)))) (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (leaf 1761367) (.fork (leaf 48934106587207) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 48934106488855) (.fork (leaf 122610110881991) (leaf 119311441649815))) (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526963769429))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526963769417) (leaf 103971162662587912732344344))) (.fork (leaf 103972048106303450790821912) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187708924056) (leaf 104576584825608357357961242))) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 68725987057693))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (leaf 123709890928845) (.fork (leaf 139103053717709) (leaf 9298167940976811278492)))) (.fork (.fork (leaf 9298154428528259072156) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359))))) (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 1843297))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332689952801) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)))) (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 106993846205060452603936802) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571)))) (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)) (.fork (leaf 107598678076773038304034852) (leaf 130307497681093))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (.fork (leaf 61029942616135) (leaf 131407277777095))) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))))) (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 57731273498665)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 66527500509225))) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 128108608659625)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063176) (leaf 131407546245323))) (.fork (.fork (leaf 130307900334283) (leaf 138004616011979)) (.fork (leaf 130307900137643) (leaf 131407411962059))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (leaf 62129722712109) (.fork (leaf 68726792478821) (leaf 68726792478765))) (.fork (leaf 68727060930661) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 140203907735787)))) (.fork (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646))) (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507192107185) (leaf 132507191877809))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507057660081) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)))) (.fork (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))))) (.fork (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896947))) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))) (.fork (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (leaf 134706483601589) (.fork (leaf 9298276040562678857908) (leaf 2023543)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (leaf 2039929) (.fork (leaf 66527500640313) (leaf 113643749955258445950943288))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 140204713140467))) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 2089087))) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)))) (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106302))) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023743073)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))) (.fork (.fork (leaf 3408145) (.fork (leaf 3457297) (leaf 3490077))) (.fork (leaf 3522845) (.fork (leaf 3408159) (leaf 3408169))))) (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3457327))) (.fork (leaf 3375413) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3178809))) (.fork (.fork (leaf 3244351) (leaf 3547567)) (.fork (leaf 3227973) (leaf 3342661))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3260743) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667))) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3178841))))) (.fork (.fork (.fork (leaf 3277145) (.fork (leaf 3359067) (leaf 3318163))) (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795)))) (.fork (.fork (leaf 3309923) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (leaf 3424627) (.fork (leaf 3252619) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 67))) (.fork (.fork (leaf 195) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 11678048302))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 83572547584016) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 85772107743256) (leaf 86871619387416))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (leaf 123155503644696) (.fork (leaf 125354526933016) (leaf 131951596797976)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 139648178307096) (leaf 92369446043676))) (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 116558702215196) (leaf 123155772080156))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136349911810076) (.fork (leaf 98967321215016) (leaf 116559507521576))) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 123156980039726) (leaf 116560312827956))) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 139650057355316) (leaf 123159530176596))) (.fork (leaf 125358553464916) (.fork (leaf 136353669906516) (leaf 131956428636256)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 136355548954736)) (.fork (leaf 139654083887216) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 6, 30] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 29, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 31, 19] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.upC 31 1 [29, 27, 23] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 40, 34] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 30 2 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 3 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.bitC 48 4 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.bitC 56 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨(m.pairC 11 0 47 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 13 0 59 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439811,43759407108,39464570885,43759538182,43759800327,81369497767945,151738241945610,362875617185803,327692318838797,362876690927630,362878838411279,433247582588944,433251877556241,59379265671186,182524567982099,332092513292308,340888606314517,464033908625430,340889143185431,464034445496344,393666775060505,94567933251611,367281180872732,376077273894941,376077810765854,499223113076767,499224186818592,57720213538,62015180835,62015639588,57718050853,62013018150,230917039886376,230919187501097,230917037920299,459649822396460,477242008440877,512426380529710,442056560644143,477244156055600,512428528144433,459649820430386,512430675628083,477242006474804,512426378563637,398961164933269543421546551,58794086456,63089053753,55033827386,63089512507,63086891068,34536232497912903700542,239718501879871,459650896138304,486040249208897,521224621297730,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,29798928458,32174977212080062009419,195736426352716,208931102888013,195736424386638,490440443531343,477245765029968,490439906529361,472846644777042,490439904563283,543216462696532,490441517404245,486042931925078,490440980271191,490440978436184,481642737930329,427975384820241810414702682,34536448719079703908443,244119770468444,525629111111773,512434432610398,525628574109791,543222907768928,525628572143713,525630184984674,521231601340515,552018464051300,521231599505509,525629647851622,552019000922215,525629646016616,516831405510761,31947657322,33021399147,31410196588,33021464686,31945494639,33020809328,33020285041,33019236466,26576785523,22281818228,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60941766786,60940718211,56645750916,302267762492004626020765829,274910391472262,266113223659656,266113222611081,274909317206154,274909316681867,274909315633292,257312834621581,547622564827279,547622564302992,547622563254417,556418657849490,538822176313491,538822175264916,538817880297621,279308438048918,266113761120407,266113760596120,279307900653722,279307900129435,560817778692252,547623101763741,547623101239454,547623100190879,560817241297056,560817240772769,560817239724194,543220758712483,543216463745188,279309511921829,274910928015526,274910927491239,274910926442664,279308974526633,556420267085995,560818315169964,560818314645677,560818313597102,552017925607599,552013630640304,3723878398533908715133967536306,35421856273850892062903,290175846307156131593326777,295012731564574974149791931,311907879299243541086212286,23909610725211147210943,36780085441,38390698179,40538181829,44833149127,37853958345,38390829259,41612054733,45907022031,120960507810000,116561923903698,116561923379411,402469848453332,411266478346453,402469311058134,402469310533847,411265404080344,411265403556057,391704363136410020340699354,31289353326164871090395,394124871286943072905269468,33945864629959086248157,472847183614174,481643276636383,468448598135008,472846644646113,235322603573474,508035851194595,516831944216804,503637265715429,516832481087718,516831405248743,37635807919851809476843,111947714796,110876397805,114094936302,4209126706414113260082641113327,473913975381508598435877104,494455678061052546466844914,24339961177119318538449310005235956,3644784427818549221701916823797,295012731600610359648588023,2060145022143449308805405741304,113021456633,116241895674,102822875387,301056917940763964056211709,2416744296976998214624686018815,291385511383846930658562307,36750364204313750999301,20771653705709708026163038458679558,228513546299462681098326280,85080409585223917500413821525277937929,2387025268239992790898769662219,3268312835528038054057002471693,291386101679666085457367311,102286266641,113023684882,233350578031698462420898067,297423793991242605182685461,309521760167592166357209366,308311653576219430940381464,28042366043830084112666,2535609505025548435034754519324,478750269027835068952154397,3723878398533872666537954611486,2535534551181992440463342178591,102285480225,3819501137640591651,2535592580064181918814509732132,3773396000105323967912179667237,2535609512110016986025940717864,308304126367774272855937322,2198811231504886504404969623851,113022505260,2535609513438380717716632736045,37783417958417406103855,2535592580064073812629827588403,20771653705709708188292620749050167,67797605706495997883648211980384342331,309522645683378482124132669,309522645683378482929439038,102283776320,680645826161727554313344698854611398824258,2416744297419774144189433155907,309521760131563359674536260,302266581756288517379789125,309521760077484981921517894,309522645521242299274334536,309522645521242297663721810,10304702164991478401066422056653139,309522645683343297752043861,309522645611327497235796311,2535602251470738833650763174232,10304702166201142054406405964435804,3050424501049752422387882791261,37783526058004213338463,102286004577,3773395998924588214412358717794,111950074211,4129922732009881355041239863652,102284038501,2535592586410618522293267632486,309522645737421677652578663,2535602259293131203978389131624,37634727005355653271913,4169529558678970041954773569899,114095001964,295012731672674566863458669,3723878399419406515654096589166,2357267556681259363553881133423,1881880445346907620353327534448,302259054529800367040696689,2535609513438380752900200042867,297430878405763610013012340,3773381483992360453135567819126,309522645665335495506235770,2535609513438380695726400180603,2535609513438380695724521132412,309522645611292299977789822,2535609513438380711117683921279,3763492480381408740881655828864,302266581756288516842918273,3050406367162458202950262493571,2535609513438380717717438042500,29856974740725743986936139547644294,5397395638355251557166957296275062692178432391,4159629665732441675994727584136,308312391481982579375968649,70456386216624323759461067773664432525,23041728506159402222755218484400527,372358007887384040822149521,2535602259293131199580342620562,115170382227,297423351269384840449134998,3050356800613450062417428124057,3050356800613450082208637424026,24339961177118580614623374885818779,30992789678531565876414272769593756,30830520495764186554687255288385950,1938453072505124126963317885601132298506656,479948568225676996370370978,297423793991242607867564452,24989077512599129068293976579412389,479958604479581744309408167,400169500385016218778800552,70457359891139638563532955323616924075,3050424501049680358194627776941,3773381483992360453135567294894,1938453072505124126963317885607733932200368,30830530399284500837764636974944690,308312981777792938081489331,30506011848043778176258150432543156,301058836672297609680687541,3783299521304960605267365433783,114097164728,29856974740725743986936139279012282,115168154043,1257898213499594034883698889150,3723878398533908723922275439040,28558900489821458297999871284515268,459410555597551108461859269,309522055369566930322854342,3763492480676610742045980365255,102283252168,3773352469772257303686535320009,2436495720376259463445486866890,115169989067,301050571432061101766021581,3763492480381408725488492253646,162184964378319173067663356096038965711,309521760167611944681116113,3763492480381408776077034000850,301050571450086497807176147,36749337333016075899350,2476177510334501825987165655511,114094019032,241814238730091270764696025,24339961177119318538449306784010715,2535602258997712979467032629724,4169536812676645655884194386398,3723878399419406482655862362591,372366714822651027402133984,5397335743342004957008384139956039195459457505,36749283289818937463268,23041728506159402222755220095013349,163514598081719703039442565707602858472,34831632655246777520618,285340734711801393967174124,680645824944624516937202231289189549871605,2436545287220325404174139560438,23204334447303388507430738125689335,30830530401702795198825277953577464,489630011036498777707057658,3723878399124258614864468775421,32470161148251430588927]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 373011551513624359512221984839931455661677539296037874691696996571247489663578835454306277173125409106371026877654490728365727155368475930304021678150327099490413580909473946438744500612930606436701013103884860021052894080744534756196118013377650218413232064519755466356999822076787180821074851202824536091965475803330931625323191831122796539706746424549288715726675974559069157481866999020223355485425403002675268169467280577360721597521904519073314142194823787778796762525501040738463666664710662201553543988444884942770902138595474391699285602156253953299523737579063438854204242392129357938517132388450148072380364678013824244268249960865035482522320731482849846099876612958676716379382411656587930331333814883067979296168808839974142592001628646235263386716591065917105806618517701305477872237964244079262026266404998399490287437479625398653462644765317121001490454413389179447266128376765560023009576417607304718441335140854105144859389922301376708289316174352999792436256657588413705676901779548286180001122173944463672057658479305554744735826287860822007682448180371029652021644864152300372140508797993719912729388285635177959943907237398220876134210663459421060802630778082570798825098775659835596848962015891211240794353120676834840403733905511174111699435643538741494802228720789684497900211556142564290145360191658586167847953883235284451828499118114217599173297536946677125234581706649051463818602521699747057918936084685448643486108440122925608971314329809705067267768574084269543237326278031345393152810354172312684131698207410751313909153839321305999078178303375554253534856914217095500062995702789806952309567533914001716156818757946586822059021707059872516970066041295328099866188127549227844025642781274222569010264942102860546161761003798798547069560016598317702055728818057140385398473710475034484546885307827383518251738758073954926513373125646531537481622338308241721558550527691288898683716303927398834099898631295725504516638725530909315875215649220594849336589878471746602013433689335409998910610077806089463265676465887079994442744836335829505541049677492474667508088991313181449464569214085754124364367323131093646993175889903148479750494401347084909739371301871864645522092285698386741455274580458611025343497612681223869961177233036102775488576183145547731566160630471841057870613843669971724382827131980090395118930390143648144208431468456511872717358533214545140388267707354896927456985331636771829030435130561578955254667442536430285096373110630446010022183926016291367988038747331983167732041997094276552726984626658816552554276316350879660878722647540437549502904603755319909143177171338188720551104262670165488360891634855874028458050881117845329843126387596573807502597925969685911210531014893529844717698306620820817051551159074601001974234504594613724038044874921796915557277486440100876996645966744051850453891681262544346804084095711123914543428483874731221277326940153507710018304609714431018715623103163774699607520786800521511391978558134407590246709927822967103478167287256009014329023312909463534142382377027738703514268467961295955907110572200540813472063201088250556556718487540625069087508937612689475920027135037446661382380716272320881994618735624624558763474812337331556459653799720360623418076921300600559796823462139689466472147108728841865769431696709334241985002568233764058029688081630809824192877547591253280501555910761122882423287639543251815802417272139255077604694659316996838791876509838485474980277075928518364404429742833803834116651329733317488549049231386494380708623407039216045422280818690474537756914835787833131302609536570658551735486255949855515269412749138079046289472466285729018686557155822936638733214913171599243415354261187992687263376904357734622403535685164765016603587938374493285969068905760556690712313620195084403982762108900331458073945897173563806445522131801275779791982254080814490357183132078823416440916314653507591280142664068676758530315440765036846425556690390329122618700792370396564760926176134182646671559530483072826008548313649157298042028988998779790926735708653242503113093377988179105561381362738316879296655874003532774051222218556767736320950562755977616182036720234116052999277864375320298839234053769100936419235943943680357898712758019262515031464746459716010299866082542400286770426270070852516607033552040767724162854968583962668342939346237890552432037592040450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [454574999821002989960434177,696981374102783361978372380764608531010051,302267467254038449236808200,20284846164662158320711406885868043,23909718829193849737741,3773371812585659403318149386766,32321614270791040504336,297431911243254763545629201,3724005336778040008708384887314,3773395996563116707419159269907,3763492480676610709047746138644,32026394321216353145366,470287197922664710911758872,459410703171527897864081946,680637185043761743939122031412482794525211,30506011840789780536690616122511900,304684728561435151883964957,252571493783271832245303238704474362401,2416724951802412891149093474850,304684728561435138729611811,28558900523671824005096054224491044,2515784337298990773596983136806,2515784337298918592857642897959,2515783127635229215280086127144,2377133843235266624491384214057,301058983453546303978213930,308312538371234079026450987,278084522940432890337169964,2377115705658155273125211410989,2218658173032152608242154607150,2387030109256473937207651734063,2466258271770738274801195684400,2515764992124405432534841430577,170161387157173928150219419109294871090,2377115705658155167569947660851,170161387157173929478096762040230875700,2387030107042054000429578850871,2466254643222373985439045128761,30108185147923100734010,32173968282603196322363,33945143970446965805628,34535439789602838221373,31583672463447323906622,285340291935918021595533889,279289906697023172663087683,1257898213499503969488221246021,3763492480381408787059264885318,10385831787687244639828752843969101,493256788495342665231176270,493257378863210619048628815,488421675800973269150011984,4090301392622498481251604566610,113023029843,475112864947218479671546453,484794307758040261008233050,282920816586765961681179227,282920816586759363269235292,282920816586759359511138909,282920816586783553867223646,282920816586759361658622559,282920816586759362195493472,282920816586801146053268065,34536232493500894810722,30255578934535570723427,34682797512225863111268,25680714359858115908199,23319423014440050365034,25680606255874872971885,37783417951811477475951,20284796639806441709928707762426485,18661797760679285384930869226771062,291385954105665107338072696,2060145022143449308805405610618,249913037752058904137122820188529234555,3819512132756705917,2416735833167861145145346495102,763345239154424281661693725914047674535341554431431297,2416739461273719756116578144898,2317670402008627023484705051267,20447046011897116604632826269274757,308312981777792936201654918,2387034944959824453321878147722,37192960029468036305548,249913038346299138246847887131332579981,167502525477800362327216208234809528976,155537688445777277235920120473191191186,302267467019816075650634388,27156778182317086839446,2416735833905766943472515977881,2129510768264001333967905723034,2436525944407211570107343934107,2416739461273719729718365950620,2416735834053088597730331366045,2466254644403037663750494360223,160190797717480926928280161294508757668,10385831803403871311258012858880695,277154422952952319775224271699651990203,250569863037254002317148130494045098684,26566121987203516502718,2535592580064181918812093321919,279811905220486822755186768686405522114,304684285551311819914482372,3763492480676610673863373525701,102285611719,2218658173032206651437683053257,1248192556024252897748193200871352530198125431272706775,24339961177118137820708011818652382,10304702164988673919436088834691808,3842681951956134581177951195873,1248192556024252897750059400435963356154521565572305641,10385831797359241744817104956592878,4159633292952730481638818845423,244588337076039802588686110220977738480,164843825948712902804893973393164374774,279289906678997778231399160,299846662153940440689709817,2218658173474874466011183846138,392916535835196397548016379,163513705180270131314024230653755331324,32173968282603196486397,82955899646,203121971115918910366159615,34535493832798366831360,33649887725956128477956,95841587973,3060328028448395935792596390662,37783526057994817868551,3050424501049698372588841571082,4040787420632753455921579234071,1125473186273193690495435806302118689965776031868654363,2069121502376488532258625379062502541660959,2307797108824511204319336076065,2436553755900015493231129432866,18662045389798590186016410996314915,86238945395239538781629524705344912843765181059881,2218658173031143788731215647532,166172485690398457189837095243128574765,37045314008291889779503,295012731672674566862410545,32911838036754411623219,696981374102783328122250460749541778821949,295010370201160965587342142,75529227005228871135702049142757231277619619600500240580481856,2297893588806168727225953850177,309522645467177112707240770,309522645467177110828192579,276876482852898336196399940,15172846946064445349809529840997192,298634195532300556176200522,34831632655242214118220,277154422952952319775224271699652514641,1339506269842891821955375832548626163045205,18661936393037690584995360441897817,2357267556533577324573147829082,20447154954256206821151155791467357,34978918342278345528159,507767735956113064852329312,11419370057883928557015418172918096133461119844,696981373615926269470915442552304879702888,10142403264407387126731452154549097,1285060426603059688532028570104323189248874,295009779833293012843762541,3763492480381156550297638572910,37192905966481298559856,10385811996363685016678019982037874,85080734113695610434880810926968804213,85080734133492979066594167933251490683,285340734711810198651147132,85080734113695610434880810926969328511,2436561009897618968197820126081,2535592586705766442870347633538,309518217906306064357266308,30992789678531565876414268742538117,2079965348098392102719729728656996691612552,29856974740725743986936139279143817,24339961226686310250395827815453579,2357324384901914691888170341260,11419370051901022926416222815505362517492503442,35421856179289668883348,1611747450475625213286473300916752916550552,2287990063768852693607158780826,1238086335986491268133580739483,35421784130496021435293,229723062631075845329589151,36602375944750834127777,34093618750726335108003,309522645232919560387007397,3892234614885201898028365321127,4143813095423579048,85080734143402544010713867017989526445,461828407020607583086941102,273244834714925284021343151,3763492480676610735434146157488,3050424501049698372593137062834,4050661917871631396599383659444,24989077562165678022353925388407733,3423140386208715703,24989127097901136785827552086332344,309521759915285021760066490,3763488853161210035830299431868,2466267943767591002193298985918,31288920883831541240768,24340010752750362402902629859857346,74445774203715787254945616538280203203,2535609513438380730910772794308,303470489178627027497653190,24339485793635942417321298967958471,24339485792427016597706669793252296,2822654423304230979103673422793,309521760167585557207356362,36602664199304428950477,290175846811662643952751568,295009779797257610433041362,85080896432393560500852723380489982931,696981374102832885625458337764288428250068,309522645683402684265075669,37634781048553328579542,170161873994446090742926733858180764634,3050435381382074904257051628507,3050435381382074908655903445980,36749337333015270101981,308309291618259886177227745,1604557696849764294309094101987,44214974365898902536844484252674918008472383722469,2387032521352242679496432882663,2416735833167915194939288622056,2535609513438380717724418380777,309521760131583148199023596,2535609513438380717715827430381,20771713134087214659384079620969457,11151712112846314364934975364545932863846323188,37635789863667294770168,36306507388855183971322,23041778062448813709110373809427451,166173459731331928607828339608989144062,256314705953921914972574719]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4345544118520509944404309667551598469149805820061491038584063467896664321832172197112629356096339053458344428093884452105187555810564899137952666885506945617372865768670384144627939099332284419677643054770844735445157526453695887093747332158230487724778100260610392821500244201536532813431763687878424619169528286451863576818899439410741918573459624574590923095954645538695734175293344256555091582006599224794416242118693868656147430529028862734985089023741927745841057658389650401192899650679918316963586967197211128051172420560814042689023586500500317103557121183363006156444853101667700173456247018488094041035968289005171188482790606074826909418247714463203908184705299274647916123103897272687624114323209995414778423925629300148208871982384847685288291144827906035541067968903924409730756008949162733239259735889647790391498909529140611131390966569356107963429133242983077998442067888342167634879055712573145714417674768137150478594267480646246267820777413755779352339684020315333536137862815860453858771260401176901514448120885823647225738513604367239797821723263707461128680167731749457895367204086053995389195526399298626660395480039425662327944180701375237733107678022225490720811344977805639241754419630065484982010961682381089334891785290042548074308979741250333859754607193999801704741890484332823089338026128234014624875198154721241904603434739034254446298162432368553114259717512807897550476304462862630159674536622240799361759073033109264729400466462532717372150784397164090257091596030060354245054964038422888960307543612770696241089964505529949439886707718515122892522981577169973027437922403103426834580872541489481757122812120481092883700577501650639918123960395419240275645375080473495241668443981117233064388527759300928940708584563137000947723831297899812341586541158466898439013903969986453216062976106502608547161194033164061058342752421849281499897821835890804122551290253870136240383491679084020105770248015572834720824528438125948441651159346690796907302961375124271977378364649046863361284884841065703736176923751388038732273669703009766363839469093829480563445100667659023552357798135202711220738547602000522448548879057682809762665246551190017297186039017838537939997200951831173071009211175015036073056815829845447441377941141431796879977060295804489717337027694702785860741668006120456265710725231392360855396008646224276251444322640270742998031407846176980286783873028301128466546268854755137360962821487823957524617308529118472604670368966228360927232318643132026848822464866007524428366853068778794885837586314264466433772304369188882264496498223969646064982188417430665668559412862724408855487993142587494392974778489613030479114118249170011620958491089859940408518877720683155991179181227562398627895422397822024215736676224123582785931622711269936846566718763653327071491036423975150233197179833602611587706886776545676114125178042148552599920954147411162674401653732163767500642360954473444501793819996192918553867242082321448869706895201340628167493486303300449231059746319143579470510979951625839922653525618488869233235139617365235553184076671298954467187576111752854158458217625429765418849414033515375043226623510341888556939196194404708713250323147128112806876958682690627989733285042227598558081056700796786153986978484141844241579747677107428990371011027809917774132209631924334351050948770114255598116305149468714945871120047675160688547127040720636607131468047692063023188799815400371057757633084349737638984984033369495898029547319247993412325391850185906352580962763728141878505596090673042731585484765868906921038195059287997023813229536973718028759573249990675967510024095836388566286254762593602246590013050880925446245652740784210890409828258335993351507729484653312874669041759220175132322731226796201787733374120621262500536001544259416303600718)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [155537363828188413600327563674729059329,297423794045288006176936962,2476149696628070683185024570372,2228552017807249618943145874438,2476144861367676229619079418887,272040631477986096472167435,29856974740725743968868964479964173,2466258269556318338023122801679,302267762492004611255800848,615300976753017211059428764651775691265042,275659882034625200912077844,36158356792969037354006,17687865728453443381344894085501976,170161387157173927707209330964113921051,309521760131528181208060956,85080896432399606901774991719746802720,1328619227943772032709028129525291545269281,2436545286334863663240038781986,34978125583382422361123,1328614575402279006251232184751584277435428,2525695103493445145635467236389,256315298033368850871620650,33060384775652712027183,1355847134777367443422545410795366463050800,470294576908542163070751794,19797899940475415060339222150616119,1274166737914488073803957608871502264669241,696981374021653717515889109242017319883837,2268149173217337386396398687331,243021246520722781740602577,3783299521305122776650427077845,31560548568029630741587867428132056,3723878398533872664346716017911,2535534551182010439466004026617,2060165573882382757501375616251,251485055405562098671293692,93547479476062880168669620593384531229659378750724,51428197180698687242941339505801962289809500676736575817389322,20284826335851861729320266833138955,2515784337298918586260573132044,3882326258719940343936451810574,147559723886829213781540069576207504655,32616690140372225660177,37192960029470452225299,3050406367162404153155515979028,83084944741267384262372136243547477274,39881383658228796870685496806610441613,33945143977044304172446,11419370059213156067468600395474108281732732368,1393966071680818096292077530113814041466337,93547479476041612196188796507137907790435268171234,170161873895335928148622047890310436335,6277865060527645155723382558245314054862892900646352852475,1339504273080231164074315606944415327393278,299836036829353977811047935]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3981412418923681355309960372342886601003354839782330637017597522860548852919617906506555299231137027996356563811892091066163805321479169979798621793964154061204166671316110711976462740472279541234905284127392437550945243056264978111473708692839632525308860302418644126805103070752115439553399028359316224368354960849432357178099764766792528082310700818924054785275586342320109717641762454474552232554108897157076424618005654363329146316449442921376443069566941181804866791044177438851476263118212585476914227024210302393326186841474452918279616475968474314027916392941155356910718044075176604406261498832962838913465795146320422223504838534369098008953412132802539523591496627297011370790177751963608804788671609091912735103350420897340690259681387252621067843027939499627615691500639953784755605434346158800596904907029519140660052938851509363101650263326891592598284744080333337385988336976440197974610096976653498195410873837982737293798695660374245089499943766170144078489444464352454724220460999933394316992917328092726165098235214468539056469928675812543589214886692492081393725876435248322756439430374152270800480391638691089787287802237421345510964525375586422953400096396194471545026143965883578680455506475866596704780608325347602405576710543103949571020821558928941233456138207177193708767825590688641497502314348126639191622528487345238401765901123509118259550732938520821332050220078338666923443374552777442379665994127188341019944549782397529356662183932398449358016206870918925250267737260560637551252762128017259467689655071429257449324279628797904508960474941617845292720441184221620008774746361125246478628358467475017025487604400938631951694690538306438524477235544777137106489315528474077155065206950345225698707376261650340228754100053405623137379940281241131508986778155473952256120073519087496513209302218645941850939453250979877091582695549797972540238070197953495431809427664915491294497773467812959064654712296415472148501315069513729305863153827135893986729994803980473302328241866201644396176492882728193625029575612673582984460302912222115814471369641883371534074203803529885316081755231013810320886569783420771398798909842473406853196256693761183507760995849339207707246132718423004531700840476822591559798615858611446017501975038575148144977238252964720138139971742738369153115062377469289535774002019899900281392659664341030795218107117032112848333605455105713192639766546517509725431029183131624242225765666772271960203053672860915190977142492707832832092906168000289761037893752874713322406025371864662607666108580027435478356892337860535959690717314792414482794094803415566280510000350692425145016322025925561588060152684614140021351616230337375178475814903280442396292703759984539372657409038279782881092785025792932803133869725593608879533790066801494639970095025002134088124157263684533412576063826710715482259295277151537895210533831142160135496750951275856686614422910625863218558778691058462500048704627250519899540621463481246978077946540938977615686773675004598476515613647306621474)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4017553956854797842,11419370021990553424481515942245612802968131125,4594082886394811960,281713661888762991908492858,2525689065948707416132702443070,37635411574486292731455,309522645467177113512547904,2387032527107626828288611849795,19960278086147424687326396943177288,276876482798848542256010825,151133585935835589569189451,459410555597586292834473548,372357417537512892522468941,309522645611327484350404174,20771653691199793709108767230793296,279289021235282238562309713,20771653702080126085640429803148886,264782796915679820830971479,454574999820965605759784536,251485055405562098671162969,2971186666095715317053902722650,1267801730861713414372449490523,2486073775323033812326495163996,1238086335987229865071686882909,3050430545678850488933465331294,2268167311384726566704895465056,33832327020622881016240913838642787,1393966070788699087696407362373455683786340,10385831800987052239343518724265573,10385831800987052239343518724789862,20284846158609854566378692655388263,10304702164991035931339861804750441,10142205168611741242949953351456363,19960169089388443691848181800867436,93181791801851533230707890896156936105187093517934,23041728506159402204740819974919798,276871612173775768615229049,3783433726238307566280238634620,372373504827760416759912062,680645826161727545850863673286640745715327,1257898212318209692665838442158,3773395998924552176819246732975,149553809398196612815470276794431313585,297424236695074984881854134,309521760131528175302448824,307102431437614165846136511,308311653576219420471170754,285340734711847580704872132,1101550599175946048341196394358428996023211274939143884,3763488851832612035582506211022,309522645611292308568741583,2387025266911683102404143879888,24339485790008722218605243905119953,37634727007558166058708,163512407106055497606972960848680130261,291385954105731089848112859,309521760077484977357625053,2535609513438380717723344639710,304684285785520993186748133,3050424501049698372592063321837,696982703574088823093889658419789171922681,272041074794409176534128379,1339504275514120314093336072836346551310077,309521760167611957567559423,1393966070950651348142175207610516807358214,1393962083753946954199307821546597304243982,3723878398533872686337485444881,3783299521305122741461758973715,3050356800613450073412544403220,295010370147117773816502038,9219948180236331739198779374318183907072575240705706956567,3723878398533530359980925163288,1339503611224640976504080513083081382500122,827634513957428839140810801590023917541150,1248201325078689268580031120326372520496109681482340127,4040820060596523082821065774881,3921977816825126576430749849378,4050723570284292456301744756515,3931881326512895949911428831012,33102397959379702426534842272061221,31885453383159568895173101875894054,827637172737938967466686614445817197631271,101030415298574958365500726903787231019,1053646227072521745835786616353030799242955761010284332,6780107177538353196770797476916514384370669358,8729549602774162507820028916155467004919289111746164430639,295009779797226828402890546,6780085394813517536635263710910732688230127413,233349840089919732853708600,297429254335577019732662073,2416724952245188803124070225722,309522645683327902709421885,32209971849764710132076246605174593,3549170796561995586,2278081712621898110508504717129,33102397959381178238160114515973971,37635645818847963879269,156867484309427891331859198735146555238,12332715314162286802272137536870247,299840169602647393510889332,170161873984513550158314790188755982201,1393966070950968268045935008809431910324100,3644649027684030510063299106693,85080734143402544896157597950016788358,10385831793732464303987615941826439,2535573237251068084749593450376,30830530399284500387288126004828044,252571818856393613757007678943158769551,85080734143368687593267697174912046994,259945322245334287285589909,1634276720273350738704595687318,4107678717906163608,270831410996936424983107481,309521760167611957566511002,275659882034475649077090204,252573928385564780013276437668684371871,3723878399124258614872790276004,160191122354913103394209748471715207077,3783299521305122723869572929448,6780085396807116072028018440829062850707330998,302259054529800367040468919,455006387412025269305625557486471918076443502854739897,37783526016212301486011,170161873984474864384387068675922597820,2535602251027890870687674144701,2535592584787088897419703752638,2535573237251068084749593450431,295009337021345646195939264,1125519959678431445953234826497633251140116385191565251,11419370059878176119613181171605576674035111879,3727412324948426383015043465769502111350405871575865956296,35126762546024131368905,309521760077484979773544394,276877220704646869425493963,309522645052762382226626508,11419370059213156067468600247647958510970083277,20771653705709708188312403364812750,170161873984536521077053026052168488911,2387033736919700929538910525392,27009258235530949957585,3723877190198438989235613898706,10385831804610435641393031767037907,10385851615280202633383372511418324,85080896432375420562882314982115383253,10259377372023350377301400671686558117679339478,2466261898843615266238825764824,170161873994436420959737380287384655833,165506167970094456809701021044643207131,153829827436263045781048985489042900592375967717341,112542406159876331817755783109989405622484433311711,170161387157184809810473293702803232739,233349987663821710362941412,233349987663883286235846629,83679444022282560561361577843235608434797221517286,10749993766391024086415186473684822070810908648,34156786144698122583623128519907305,252573928345897506019594799045074884591,9024387426292149115675112204876121785485342506050709395444,37488107906035926079477,256315298033210502675077110,55542102764175871608733022483658782229732511651831,10705648194920556672142854327890366880895735800,4468072241212069882,286550102550648480237819899,308312391463996776758843388,37488252056408374024190,299846662153944840078628863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22556494397156913818590999361521966310934149743153867094418597384114906309298918849951952588682210435462064957523570370734416195057229045262484485443900804900901021595105893827058295060336427566727554140033418889002125046752255778373188671816872433762102708032061356832741494948680618443075181356243520511312321792884631696676808893903664323986401511751325271235078355024664449102062556196553678006696213367275232510896911505621345692136334337975706035004091728837999010692855723601725127681819422535286827398619579461325774830777119953020305949215707951159695978306721057342856932857708925484902561268603426512018620620549904431239219245886253341347574287795781849022259985935815430300907083022853910254913472091970150633385478715978482700038004377601209536921780438184152432488050115124252645590680781916925682895945158655099529185848316285348234784419621573816170443128552442499683708307705124816353342075007987164192622822365562836095748498445057061025594823219899885504432219608289507530937215338791712466008299720469052494185981622498005911617080940145016707095183417871071639720488139469584326692445085788787549315364315582984517982105567505555911689228990751397741534232155141972959583863504905174763209205676838541784890562073111450907715124875081164250542452421175414620460098704140685964829578870795684501526571328257213483460574647050827092084788860764093289854337627880529114753897512295019476090152152946491611255942145416793857361703220930137381010857742310061014374376328284460345656382236606135952019287572153586787631390502825672469698632026299532782933669458624716678403105543903403230981883369695027390665777028575939377994192621045407590031985202409877368491060919429085989994440592239077951750773271634468642055857414608772431594138442171504606912757924314769731188628856869109769144291403585563225863633797698946600221330968267570081938815170236737601429211463283402845012467585911049413882336867558055289832854625445260964422574265227654627991230359801303664643223300657977168744566270494219971168147563070136988002356411201596353426148029175643547819675839535014709348688838801507352918380639671394782386042991214642171908271348881965917185085070171435829907548122800123943915151071294477468492844070274866700980178853188096596329739644484530945370318463358837738611138392590593141251654241601853426267895643099772871574826725835898100599244029466397528882448098129650426322571995358146103715220326839709369205278082778475352813424307413184504130078797248839277837050846598766824208286272554703865695538315770146918755080821956305336119060671890313118552143578714164656425968974726373399508809044723210716264705157406880079961005095171752301138701620338477695933558637359413436403350243870562544408716414087000299434521907038743422672796818926599112836821593647376428557719846522604164532239455292900227205541640039240640197079984940542274947813132506077147799162295909815935912961177872335028040230000279448605210191308003298974520495942775978582620782738435859865178934530470637740232598001357364038697926072548100924670323487890263629292494992732340388228858249549112157619928292126795205547137705866444697463888256812915655445602635768930069345788047385166382639221061402041049671134267735713253621702788214155657049433655538252882965775129823255456942280151325649907655488728949147689693129512971969210122642987937069057976043227023150233822895871171291231938888100017471511427183617021540869777609828359682796343991302807286106745489341114542746908710853098812486894121224186635908327926933152962744653274432761387901310405236877273702437670062326139217819698829662414584630229799681594095005430910166326069201160466389221291278156624137011214431238877826960448306470010260844487344891506072199151443171901483584035707725911211860413749292779963069)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4159633292952478238265358325760,11419364609377805867747980109156339572227708929,5709671415985387303434368606771769558005454853,1350391977564850358819770592486573798496263,36602375751213432477704,6780041841330062452237917783649753677267408905,2535602251470612717463739013132,20771653644047259471532741591046157,1393966071762314178256938989635297985959950,2535592580064181916615486478351,11419293823334002050122008371945820283093129235,706470171562447216413640861775101876545089740777199645,3723878398533872721526152501279,276868955662447781113239587,286547594045645033577388073,10214906550055186771388298875626382251512305709,1101550599175946048341196533011340173444645951165175854,170161387176977343329204002551092746288,180784176036588914836150370941794523189,92085308800041803105420169162465674205870240307259,304684285605361614123309116,20771713123199060304879221811943487,36602375751213969741888,164843095772086630362388716330688976962,259947093583189105867462725,222469359995307095705196621,11240882421880102918142110345764979321583966286,2297839181240535336194228262991,6253291268230991688719441895867597180249361351868121094233,5709682307680071572579706540964966712135358556,229802426954219930284927251998518130711638202140933527441111488785393434499188,167502768866715606147261295601824962755,33797804220431612352708,152212265350142691012145089523141580997,162184396292547003084522963881788446920,696982703573979861394791169946106867521800,166172485660683059953377648982088292617,48414697889258626307428883816672325711300171962336404317149472,766334373014073069985132437015645501246025531474581861,20771574454571847336573745136376166,210376116743724018434480488,24340010752750362258767647353641323,81756933848534357692519516704634181999,2297888753102674166295080212848,83085918475215905487503445102160288116,1633514881237727916396617031826245684042105,6277847112922341728864409370180406067574973075681576753572,51428123561043771761202934218649542105154672704774004150114788,3235562224417936000889474207619096890457975418218994206686785264884223]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1667257159219531008106568699270023029643048249220382490103014784298014941927925016945989737061069605330946038008693282374669960197010795499977322374026420516253041943089846682949567156991384685977523405109296214734941348933930783268158009712136333040458584274411524680279583531040079123015819577136706749187254462317223054195448520796503012007932640550874205632211644896763123429342764716023678422835450377628941869811849771387978002082116710370079445544036041947032304523618551243635284850147924339781771028072540453493123670522350645926924320044038649324060838151736590877655171007330180215594251416422595045337622079944214077922532105256532868607537539316713344204091392687782510913846306533638568154294705767997314297023284084043587513850808037181751440970767791458419389979871608340738627481383790189810515362972850849715872194258634882060709556133905709291254236931250989999374612813122631591045723922631401987136762006488319224610567845674874917290017892691962663750185272332315413829394567039967608668727799727572631890071525159962647597215610612322957089314016372505652311351278452839095855185178521335212253156147254433791922909836005352519901070236546817058701000352155044983176183008256932347732311316451586839786965767141435642873995579676133189482964807292704214697872933974051820713270748707420543633145373545179887529859080697581185333461732064835334903194424346641649820368417542373496420137259543533812773910088303550461891745556709042619668421031509970559741659100992580639420434620319375580841984842996701538964216864118150540655538877549121253866659239276302568211010110677981256993709092398462030951974602629666500404006133728157253535899148661804153836879393259818835640921785553254482416768464695668824917798256296361144727180747917601172974454326618717323110191721314494321254373902432817676278522925479686344022623863888953977293035174281509304305445946591318990513531776545285748223467393357634901866524698765059892890546413005230647775552794922389140491663627135913463093560901528812907803076131168020959672585449918386078746497254879003511706863357957274723125513061556751051131303222699712051165734936866182224986316375068129585884038229039935844869375445791253633707235785448865306535703685559412252574402320584104453357042348691601764177132962402672947550652777497547229673128170006438501342176817060944442069139848260541398604646803174420006128162562461719390650714702829910122709289996921419140245442690904995825227933355627778806681600405450955316584279212180993545826840995736455292569597819014677399530906506210844963921955900844045992748034607442077273384150889834965923765078937237592974150643241412919194474687395334468156076724186131249727863591381699358184460243530471864675708189969881160154024926491622374698439381063538566598720431420374008582962577036752277958162400860229136582938240057718865497253619702645200327691054509182048115614338088430086380497614612858030885436334966807097877512716886828876670823593438582389026678359596580938644153967285056961269122)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1393966071680818090246857992121718456195638,188614861694848129923717688,2535592586410618522291388586553,2535592580064181918811824888445,2416730996874286876269943757617,272040779574323240392760193,2535592584786602444881293974402,93544713905962594820390943446311780999336062360454,2416739461273719729719708130183,37634672962157171809161,19797741476890780271250157168892810,20447154954256502023191889649474444,20447115340175244891023092877499277,3819448341754452879,20690494353107233696643381478562704,10421538441719040612388050029858603770456521618486660832150,3723878398533872699523302988695,3763492480676610742041685400472,10304702164991035066639934303804313,167502525319324692124102191981284432796,280497946928776286155479965,30506011848043778176238358417939358,297423793991242609478179744,169491742517500391175157995626075790247,309522645521136743473454000,11240904201946239534567874542024647284098210739,19229834001948184766542715505777590,2387034944959824495104662182839,1393966071032216792225494803012889730620344,763344508180630834655385001966659083182177541895756737,421300393734377818460414257415689602542438029502279140254832925650,1897368296785488694604590479934900297610971551956697761280288093062696483248937983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20912812207754485264883263064819940546027481781418181340807970084208582253424240670777980227544220050081674770598598873955393200115366852455751584785943700890993978227025485672182375224485487474711565865569873033042386658418188764985863421939193449149304307512509966570859841879179503867419267865998204176024571241030048477785451902409985823377252887481958391515647211474069122192518845470868694965732215786249369865410977170115348901029555308351700372138491576910270202087178484618284315680645949364561919384701653186022313679899380362323134785030840194830974769360405200386131128491055551551446992145711420073639910850774677405672225660905154257722725316567679190732423255001110664422633608247727808595366400493605915132296745890491274313227408841783936242236604229282345057110056567629500905969186522155572620748444282317498380298586087231077017635299462500220851206996793010578976196547216738047335080964299014317449761487205126048476015146143715699985112140566545847420638185131856603221600324208059990472877316102128344914140467145770049999622559156330462710746005090591270511938509414248417724102941361228239402395478665288537815719282747594296657369613976692787949774512412164930559074886419807237959245347136726853900771960163017655672609554844179490465745204319811465834124497344031218264108328550705081044499514892578591745655192598809157468291477949940208943823870508112951916304003518205877956541710909921881879465287836818797853329615252192108927010329374595601921535539468648191021398716159295392026613729912135146708278057240954357879405447395215137558084760524153861543642318289611393705941485154192605656916120588933546795550756257696428043062364490616440035594608222861841372368088345424553519517113192242940223675379557971078164469915086601876987157215177686257419962562199142809156022047803055360168827234676711783108566233165030559964962647221854995105435359303873403936040723109357106166483913357009144676202512134304994353922841886758477409539864694906573130812625774247596587565076307265924268058301496219784844990330921251583242517800887958910426381997819395028957415818412247551040990215753748082702849696964329797890020170969991509758948176819227417398096074311868591078311639939948239511403089463833212859839585905181465898610653511511888836512509275960635641696970199926012449926441851614164012312042125253295152807459086003011160349035466016418243164677472651850684909797800247986032959883115654603876028550965977558251170373662375969670864795435033681736021993603619328363587369265400635500719253227375671644888026655245354412284558003395365790795771723537717735527516719689722822088479159317719336022209912706216398798209233037733935023187445457611887831209959685481326143863386743756801385637566830321941249686106696122714567689164131117107189372756899008156965290916446123122505889801659027597753678713383056905885062531499602290663378652624165423676652230041018771881958112818103101)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [31140950614475461434528,10973240797101630572086985925557503430237101248,93547479481510056495386305947007310190571072265477,20284846164661863190820631143324934,309522645521136743473454343,252571494337873805696006026174830353672,85080896313541645766305691673683795216,827649802107928376282215818617260964846867,2971186667128732985183248456981,3723877190198438969443599293719,279289906697023172663287070,279290349526967332749221151,2287946543324916370087401495845,37783526022810445782311,309521760167556972321348907,11330085404003940154614307076255501026671205678,2268149173217463502580470619440,309522645665328900048002357,309521760077513567076326711,18199477099823581300801970782010356433188298041,33832327020622881016240913838120250,19960000754931576289883107172818238,16227839283601689164123380252417347,28272788606915933496960445221990184152006013779241371938991315638024936950,33502710378242754944503,42188542562854931659271376759099786868153683368951738606245804431524896249,3050435389646198234879079259642,1393966071680818096292077530113814041468411,459410260233473144847769084,372367009952535209028394494,2436562212181800008981780143615]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 34142840426505567363691324174852171157494271399047576377731738220657859000094389484694282154913357057845593391350476611638782890568866636635873839680465030849978694784862689687307262447487409935226461926511312601154166541284122560410984916633300782126015501427677760551783790885754266660304265983306873423830816255229952727606655976966001535168039772866961517643112443982576924786266872220118474150970102926056963563932400214924025955183771570996046643077875642015737379135634688200881562935413568066998465820460535518299654747044493669611516676451583233200372169532993115669957550097214752480009047524956789402135534055093101603012531761112096103614927711376496501336388981243822399859339064954185977525058748936514705606464015339109279734266100580441109678496257812934016711023072585167089070677255277465083868149806358566696234806591476858062742755229648882031348453730399048152781139994292702046370143788786617623722173493954067532991563244374094553259709986690109896626003003442371735537562653916732849098653673950282362849071861109171378446445852651846742347345118812552376488722510345593595536366341283616298166537997433159190128491827425328947792412848228213698438946882136507484582259685394120151828037156606208601861617742671252464782375141839272497238761388901399680660478053231272006591967400321456883260049693230839578302349472695161100685087435007415451962524748046723242512667885867837650557578388993156485239662260102351338990037373857972110192162222209533120147060207947528656010731174954899821303888597293118819628780909481357625786305477910927416333682661058455118105356522429827622598725435913367085647174646348540944162651697384847203753178074245481501426520836726633101599798892823262787938295240934622765218850650232457053638696887815027761303599875683241571799430922827927237954417488190025182055136128941908857589570003329133615699181000943508708681742314676065684352120343817706264838617844317890565931354760143890598045147466336937380622348113857120362648986015249712767257226830552195151437840770364370530681378516066232815294698807684937667365059699472521865461277189005595888232967822885154595021884891972970174603443230332953655021565112912873850961855110132772514988264454824015494930445970158239721246216285710799581616178695251084868280036465267627956770949786887297890645532508843519160310711675506211531541106832671136870757116800338386236325056628647107909574113851203487914325730674338567648687426326410046019779477827009645988213905617501087381709507954868099804538765990124424581592825636554090879051131311737667501379203726055698741614761745935905873816333554434779817535734401125647612480298724585081871696268566710280060862387635030712639272092253670506571767713441095790510825089538822981830219142015213832030478240817980984637467757582711489992144658178525099618898710035956639520676722991944159363382319081233520673110588413912783204755746278217968668511435701698541889485734537634428975295049842049672)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20771653702077174606656817006419458,304684285785520988619185667,275661653156333624854224391,494473092075719293982088718,479965982240343743885614607,37192905966481294401041,11151712112846314364934975364545932863573761555,6277856101159507720085612732641841097469005954654231338516,3931881329316981217294463704598,706470171562447216413640861775101286195207570518187543,34977837320018503048728,19797741476888418943878138688871961,304684285785520993182588444,3763492480381300654498920668701,12332715302070518912051142906224160,18599649147371787854704949834361933109180243490,473921354367386050594872868,479965983465459196468403749,489637390022376229866053159,484801686743917713167228457,493264167553286508594863658,478757057717910958498389547,3892267258686470812385906794029,12332754920988069618488815082675758,101031145376168452748731341381894315568,101031469964062470149558731779252952625,1065618847994892884255374623554133860653894717698874930,2292243055049524393395318968478317780147766,101031145405875380420525414582663126584,1677012535331790623330734838248498289974842,101030496378690934959619012231374315067,6780123523056883652592082911810226072178138685,2221615856912058264258053073975868755025470,34535439787402737393215,152215023827184312238058231641702211136,249913362429097902845120813522861432386,2495977296375096620244014636611,10304583307029900516083011270188613,137387934032623942780565632880945682283379678125643,33242261596937098542242350193859657564330967665572821788112730493914193499,170161387038323221750205428348413025888,170161873905285391923875221680922828392,276877220668611490638077545,11419331910365458279373608044289580444928450158,2535602258554342601146195549811,37783454024602115382900,24339891873029890508270741239012982,33945864616752058211963,31879811257309774585468,170161873984474864384369054277413117565,276876482852898336198139518,280504588657459513487662719,2971207224918288568648252923520,34156647478486546852598143961931393,11330085398019168839484332857645928207237258887,1372178029771351357195844559624349263765129,10973240797101630611707111811769702385456684682,93547211562161028175344414271512174780365220519571,101031713511447338214427238479486820022,2694010198065413158121932988087,309521759789248006552526521,1393956765706000319089577135042087967530689,169494663283543911438024481318566960836,9220415121240716796650069990283628425176795926057280347855,152877447324839575794104331272217960146,1137454577008291878023728725503132646391070797787700947,3783299521305122719464814517973,309521760131561158234906326,11419337386788614451940479583725704714811875032,309521760077478384851754714,33945864616752058212061,36454819997761696734944,309520579377813059704200930,36750364191106722963172,36454369571814029139686,2327553368222667254966961053417,309521760077504773130821354,766340586804533987164877794050392985534553281499242343,309521759915375186545483624,6228804270864520306926371873015360546063884268867364331478,34536232493500894814167,2387026481888719408310579371992,2278081712621916259052264628185,301058098604442261006327771,154205377177079170097841839453871284188,165507709363891229213212785468137807840,256314707251108159758802913,127330048861683064921496327615556377113358988802662109247149138347950643922165630786871282,38772015144040775247776815391808659043434344209383173047197695]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1864652840522637525196574442245334488967708555686736688969446001624156443487857746491675214531525440268528964695325994190615599462353176114323357084850248708928168569922081313251685716579569833944802580940254448714035069313145195612084773923276255444451362477190626411182743165449182371619492818674314693602089649187848884057586799162677986028742857408415614951056168416162901173518132204935719011505945104653209664029231040357084963974503066598315713045076218926311589634115332442499048690241059511736777943997410471632574688600358859328551843854665827591531582174024451378412521421979068205470026876384284761857692119238921670478826874043834108820836716925466379478771639510537989131477580740366936583504461356846329850932916218502559249546452925421941088749939488733831999935136785955429785609612403554291016297125408507580372533501374044820790269996246433400246145874458716743806056470786450966371842606828281395402289423624955108711136246491116187516991012448546248397127368702170797083562289286565028716275977762515918934036328347899192954826065921047075383148313872625508262543074340377176394736680413148323621852723305775374710177724844193641267080175120155479603382289262594751701462878868195220384774384113281846977570672101586542778578337388204841306785240989412408556109592036230085630035263402392418463130318325383386116198066452805059550337646025266760268381522906601714739451172586113308431382161279174106266010011380877670261952692810291338267072473051190101044940665967158383330328494228846924017252789490751899186401556901022052167046946342159106040203228567161856395399472499985008532788154983785571302391656087394840920032911939491924317172120804108782496849111098572877869613023089668514721090458051359356684165820580656217213842650778369316625079290839257107199104274083842958285513099291836927532501870876258215262120728312767626998171700877397631348861796822863062941800361880052658629834899883121518723511121331435025456553646304895912133692069604435592493381206548337089815358398678190078520296825905482396546576316839549847342495539195012904878010561421283216516284335867153077567808378547253884485315515793915881712405972704661651802248380545093989261285759030228762130713190629755669196321309355066442260819618443796864176222000570283059623845026209666840393591075129959263471897086706217342618446993558894062397261136645011975986021597695278904174910158439594621607813890942582100724697622926817187911431237514381418429453627405795829341808189090424995375481304897899902599726369386562602251622324999004028310082102801166935822955849910457229561530906914875047477692347404971245883589501838675286435992222653492865252151193205136083935451884726659418740079064132301452049922868238782015168714917954738816588185207007575437006852134709725122390509710231312022073769585059197138488799528727076709757136218257238612747767728598466009347782074747059702617679252263327984998080533270805699833787262395758543804987611509638389530825566544478064330801324138629812096500685725968959295910814858654948181385207595493943966974363491339201796570421428816921432632961416908415075875342486991155129677916501146239622492815267987069251376241800525396233038330704688160605102602499108760487851655102647007567073349243899176)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51426750328292577811568396292671342590290367733706458166730937,421295170008657665277303725008912749194387159535762911859386884429,63286031018403156195898437832467836915002502869119630618998754328218717168723856897834122544029739179793013547519]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21149618801992613830654138767783703347657610808289116646181474695908912478026078776607594076554631128329103290370488228773481557924356507636857778625267270013532483222326819098066618302205627378627107140397137588304476147852260109186252672246099338067130856540606597631297251349308193955026077101835773492100971551407614800293711439738580129682088482489906115015591890719610501016903120182484999531608859731425961720499363774917545693493180078225710074810883418910069140554123544983662705781039435789248225298331829007934726585720090711782443926311795257571901591077193563951727984692744074902091048342535470828839316898397051796144099779017283346882643130604222149563429512730098003649366873301735215029738183522406625403979453223030114759405652068771597769892744034391070598006223904769256421432403349112142293022013797667878209868758231956397203188138722460605939753565024539295214857198540432165274374194400008915947519575282946831969687336103038232376978281430774596950385949973239363200749324493299796666797568633049608956343014505984363693846031007406097549595000033835785282440625621905251725077067573000663552306747991639332834337058783987903479560546216178815458370918893754679358380815086199962325154100830412786146932939641674994068767780957787967945544356234646146794156474740072100608723332132042847173206472528303771277711064612603118360400106188825949337487820825254057429272883374340062473492080998205565349262484590783957755457748040214478253039503798109437153460089584951501838461689996626236505430534180698906425857463499118451343946377204312141778078720533455740619416593759377373153037878615111747327812644611702702714775284648885718575886080615899223172691498186101319727880112142388602794450803532970997635232572428738653877968438887783831794251747811805692341848555028553828498367732228369675384240530158907188871115213628109876636942482646571118898622779289576883337622770687890971898046861194701536672033171913377256344829102151239081897629454823885959272392506283291901991017820778636159324260284315892811915770109518169734374408838306627076981940343929563098310859323085156049411418570729984191699090686059638329272297846059358562945075517380641178140872926892916337802481190138873508468886436326342864764885863273079733973387630784410570475799305007235959002679207918646591376371468343888786851898527457146714063152451940979145992058418596916966344703824479680982623607588014611908781978126891492519656158782250126241536841582610505940875065285268002944377011719617457233305317461199981778776202531029544694472945361042475726153832179234441587236919052175391426019465772025518006270797107642004084539861348225705644733908602347055080952040870816408719198419175516803078144368166691232329689781953970602271738237494891150513702556941697684)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11419032459223949563036003838661106075798610634,79552800905102503721287904070914518462109690854695889898578638,2505873561068372577623900693201,696981374102783342633197795423546388783835,301056917940763949557097181,20771713123201864696419969221960432,291385511113531982470718193,291385805883174381720904435,88066000864200967174638616466906299918124908815106,291386101679666070958121732,20771653687574787299893716961731342,28558900526093807769041019041915663,301056475146855183559697171,170161873994417072833907209796710048533,6228804270864520306926370899400278448898005666204144640790,278086146560290296689337111,85080896432375420562972393574148481816,277156370093995703936838969247488811860,11419353720341902069098750692307911765067047800,1393956766030548583308651256852466966995843,766338759660052608384344372728973154681929034371965838,2535602254422271897847047398287,11419032459223949563032376470419887143925851104,2109704938332592719011907380193,2387028893689268060276178297827,2129478124905562390154430915556,18661797760679728106788637719143397,2535592584786602458077848970214,152368325815268356634922758005418497593386143065065,153836785415771623766080751696053059542705031095275,18778055108959545972924632103671559581550257140,93547211611204231285874880170256716215401109529589,2317695794469326204018023474166,20771653687574787299862930636153848,13782688184489010907780338103688232605464667129,275661653156300639505392634,2515783127635229166891105526779,2515783127043924550215868883964,2367224277700580844082100446205,2218641246004390452394497680382,20771544752475598581766433744364543]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14229952814516836090482092842245587258252490668652193077294303635470697733134820609747412167414434592145309735966003705728171838386720372165170188919368499605798344754604871692924628006130327231239484421700938771004737973888132365996350563048751645029456075925291141408103226494510913471308696434651007306393428428537896527680326181050085744180181896986962796840806277925585702870677404968055480388504414615403207109107796114574845529500024438519613636423983535054509016054922636844874420814611016697010643227738554772420992409972049696925945933944295800106258608646247651897020998152300235626320562335057604829811004563906254641878664517730670409984457689630111580960540743675858254208474598606309721751323103453111489983166192915637630442474234863963214480283054616970251270726189130556708892653426346116796715398424187093718418925608042869603856342134875722813672743404064848832141875224185552442490991038884143009357603233475836082499621964388898769103197095177433705073047810532046298679238065124790370331421595940742584420207920641320165196036727519586328712531514016632796523501502913720180239217548180270861328491248085633330230163254812025773565578316791142466907787253440235001002697195696847025085077043410485713152194947402343907134608153892383419262998619678497574951097062744748258061911847965706653378990950999391718250198498268524243940511810123140636156466239756025893490198310815419769475555425902452882094153961080027356471005172698938016886741893243060249177629660119359641285682613507842385081543347010388726693053811133977480195987076558165301319634085124928119968733950742755178425392577629316982520672794708878420449056972634607327381386819071626762835747690353422199982545875523551545081072686477410156827392450293906207192837128505243702746200660149455969287223691660400567633558676903671245702834638080338007508528539637672174840006953995432946725663205104776244573448701838713402343060843322997448515606136829734345916793973248050530957754346645206423725405958098021741856853504844866034686541031964440189861602862728613278026595854444060139565184738819609431038670861709215310700505032536405068638025258070695170117374126479025428382544632650212325925491397234172348134266766089133596331798933698631061999346812025414341470833755517010398781364604881143571021277417658159401304533815529147939064707794252175549000496608501959876148218068387940951586052736122863872400372131249362148254085035892244986658043823330433357938447609403384825386780507113670177122391934368478139227777962281966137240019104509972560554302354332251117851902430467111808838319283747178064475486541276619110244449907435708448927946712479407790294280703180134827438474097462773171489698180522005368494286655533851132050046838002683273016889673861846676016646748583270301688699062311586364390761711784218508239166241178154715061026342871825878560816485936934039752841520355985526278173133764413014454871842238512973955904331389185926685400594862475168252014657211853422149070237846794613282323789900197413744117623041319753768627879989042084800632373152070887214661796580)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [233348806819999433146246146,281709381379446752368403460,272039155990611188685480965,170160494612280106091002238408529290248,6277856101158258774905996855490128820575641992162559403017,170156843362573368902902711677948273676,281711299840830418161771544,11419353714359808091438232844412163672947565594,154205377177074333361239402053341291548,2292243055292913303797975444791766261965865,11419032459223949563032376470438077468322309356,10348792708290509213177655770785727579744380142,25680462072491843953912,2292243055292913289290865663485803194230026,165508845783007851997804435096482882827,93544713905962594820539496251026351041030709323020,766329623133751744550648294846979802234719153341342989,766325969379658417293352736112460589295576708188742926,93544713905962594820361228048485386202211125306639,766332180761622519478178618542590309676156784114148626,6277739354579744291066164321516596961358531169932660188435,421299389471650955413932934982529934277436232340007035543015400725,28272896471382759954185623649202899130303855221973242964051682411242333462,142242325135774673993417463339682637082,421294366539635535782165937691653699090366649036405446184393942301,18599649147371625565786468892733432748770600222,2367224277700184472339310454047,90257941071642281256720145995660634546887677715747,101031632381818595604742411660282307877,55542771889990295386349994455367610083784583292199,766318296317645576768399180152637887387029924385400104,766318296317645576768399180152637887999625026824054058,766318296317645576768399180150215903352838191305205035,766318296317645576768399180150208229291121948582520108,766318296317645576768399180150208524655188913053738285,766318296317645576768399180152637887963578637619045678,766318296317645576768399180150215017909113856616834351,766318296317645576768399180150210885838436946825159984,3855693661341230863434815391919970871708269263078780284777043526722865,421287938689372797432234476163685378425066152764304493428339385650,5149771101364461573578832116096913808819416464457831182326397410223412,628634167647029000681009779796986548928151423883454036994310284599,579269030927392819416360704320266033778669344225115803362760860984,421299187353768312752992694257659194265058496805392856058564453714,11419282935627894105181194489457601286452815187,1393954771295950590991192457821750779716949,231612009416666798437512098093595482885847827557354308970101978480525118809444,1393946130340214332373555226378803631367525,3451274715279307937958731617361473783422544952661735975944551838524778,1137454577008291878688342723395590582842974327927874927,679644808923986387987813824456264333433167149130505749022995391858,696982703574019445251869830145030343927158,28272154982345457308179372677024605290577568213030887534356655449305556344,10973213581825140541570022903572300616556094842,6277679483434152564902677144525975075382614226162858861949,28485069869609223136638,1219687658213408037811553737318889773868416,51427878256984372912772309748307823482027401531268700129994135,10259377374017273569941829221327601680425690520,142907426030357999737371432664638956954,421287938713898713859501202654704924413554059826644767215161451938,231612009389705202248385463665562778814885450054669966477999882957428854891989,70000434611753843146843559652631050705457615772404726640119790694533771899811804345498387822639064575]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 20661862880242680042584688695199729772606449674131095875005967038957039152099885891076233443591568368158121279478455655523732714178984796438280231939400940744221425720552544859242344572837585369690646844603114340004585123202270423657692140792240346411210859822725267963203336715024165174394713461378863434814403193414631957508290057690211180218671609418655319012395672234257504207000563429156342265698796354557228158257556604589171673870823671553752672313577742100928353882979710789327673374885052785892348548571902495228117301852637770296634980700948562504216642710525853460855802492995036025023528485919437422681308444491689815181805011892989654775869470553512395836945754059326662735114257167141137325462520500015323134858555803960963634614925776722135503913675193974472890464323882249451305539245520464808505383222108351702024904927440299809148572216979204686048120888005027562690822850029603967398559516289239988002773053877154399113523677610472953289280406169472400868138722419009966340738300575119558601140508875196297084341833994602264094670473951263026842539465559889333423572908686640333758477230494746640457669618687048261384071214529820208265643542594281585364703978493847942198035589141490424437231107173973136714828209936606243276828982116160890526892193161275187435631272295740981069667410597275323400678430639327227054699170895820999211398721963565915993014815656958661026017015032814649556480842963765493399083161836503260838449092409923091105429889383182877241815432227116748259983524970309062436951437644009108915548159531160191098985733090952613181558655816688827053503865910234465529354981632042470457189282929212404809561593500728285380484816706032213462595077663689870419799382943020081676933534201805643230269117619626194078675485325678635849497898120835092461067614856748237389148261813942375483741853959785737034247983103766154994251389465585731065996812499762295482989994627641378140316994591111918332284027178382983708925294036344179991448291486638620285912544725114546430697906146122732100171004243954566034957683481738381944876496315202306310537077840151726351374092110388935134774457268450037144747071276313365255137899380080479155579848892333258217666103773596389546770999075495376033001323301979603135208294583835812760245934790661391608548641441618727547039709606646164944323448070208266660959316750487284194408740459221895547836148215160905424340497397006029641578736698921082433687959468859980165658931219344594837274384264200585436648917236866325360427767176692818284883963680755676935726117161961178609789922732191871171820286234439005005660876688952126517441618548004593002421865023381423892312970077827459557209941997379729199390708568632100257653846986518153941214273000728158154137286913972727336345729309126723992973009811514513464147022654709683416189264300322418197703816097716191236280100087862315865993627688680903792665350198564893696722663444190833950682102284413601512657481021772342505422397956085361474194598512001816737785414439954088244264967195078062634888753892214903244938705771275329423241615725650236259396131974206622550245283609221048533078775203251342720320099224756530362407460699524593198130038868757904749880253424224394776448742073244243246105859055285361120811330013203560075166374423039678)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1393924860745111030643600643361802629687230]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 447 s11 9728 (Replay.Compact.unpack 447 9728 53976061898946489798163126076823506621673219608093801223999681058060441324103990677114882302483013355026179633505258709692303178196740688322278386492503710408829698749689737769508671343806670360758785572587257579585059575099316786956162078235686946267802572408129255973558500399663696321107941279703062372317478856946158883232686349266971980154267143540225058372959252246511053723115127737363478619928260604096758291912576229812265460299956998767251209077029809945579009514437138742828966477385468102460043842478160553962528374436198340009497553261787607003286671421841280195393359268421206104816220034685919313517799207528091036710972377207376834392594183695801356754688815754057822501052103280388167569616253899741522415330024290814595617032473021730446983997645003895260900230967951558092010634082009429991883443814359912428384617248811214914519455354357120939032597781853575281350975280470946414771098495935255081495211473780212374461260358437268929077040890184779244308729293366612225908017225104154603584477096238793324978758101493081029515548003462079511568318373730501661241970032688893448116203572010595329758089637013297015360452969211852203528041937281437622774774970841334238139192247446847072486271943898977369064303377716809166109973030506479879584760600363180042001369717077445820548317981995086674681440738784607155506078081890319983915891627326008944680588831267445038592748533676775839587994987791007134727826578460844033850955760821051429725853036893378077780127057345409601604760126842263315252339849225269235201651875458790753044541013758713657784874172444508672057849717791496254469024203879155842332626394742173234320733620605686247321203545566379704605240964069185428439504351658247320377969941826718417921654816535308601696275846666967860943731958131018511920397925020007169624104517964719935934607950491638614321660512061883240680675271638278852489858410831955384432092005741098930608858896945780805341770451851337389223122421809716847054732099093578548973344959930072736320812909699882248003773532875657865470270544666570490303592146598240150639231349910233882413746959986757789737014391827568603000558644982259226947402645248780875561032050502486062867039508457846852672844977087334550766218430460181127087653079221897937873921113115043203726811610199609813749857959894018268950698457529215522250717114712590302208085599081223675070902244064472432107418942032011297390380128567495033627060168644877111794870476097790336015103368917564668171899445846920651118421)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195437118245590039418204304312953426377976502725378403559538688 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10174
  rw [show get s12 10174 = 115792089237316195437118245590039418204304312953426377976502725378403559538688 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 12 = false := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 76 = false := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195437118245590039418204304312953426377976502725378403559538688 : Nat).testBit i → i=24 ∨ i=45 ∨ i=125 ∨ i=152 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195437118245590039418204304312953426377976502725378403559538688 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195437118245590039418204304312953426377976502725378403559538688 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195437118245590039418204304312953426377976502725378403559538688 : Nat).testBit i.val → i.val=24 ∨ i.val=45 ∨ i.val=125 ∨ i.val=152 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
